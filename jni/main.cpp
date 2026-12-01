#include <mod/amlmod.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <strings.h>
#include <cctype>
#include <cstdint>
#include <csignal>
#include <csetjmp>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/syscall.h>
#include <string>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <dirent.h>

MYMOD(net.aryan.pedredirect, PedRedirect, 2.6, Aryan)
NEEDGAME(com.rockstargames.gtasa)

// ==========================================================
// Settings (Configurable via configs/PedRedirect.ini)
// ==========================================================
// [General]
static bool        g_EnableRedirect           = true;
static bool        g_EnableRegularPedRedirect = true;
static bool        g_EnableSpecialRedirect    = true;
static bool        g_EnableCutsceneRedirect   = true;
static bool        g_EnableMissingFallback    = true;
static std::string g_SubFolderName            = "ARYANY";

// [CrashGuard]
static bool        g_EnableCrashCatcher       = true;
static bool        g_EnableVBufGuard          = true;
static uint32_t    g_MaxVBufKB                = 990;  // Safe ceiling (GTA SA Mobile RenderQueue overflows at ~1024 KB)
static bool        g_SafeVBufCap              = true; // Auto-clamp MaxVBufKB <= 1000 KB to prevent RenderQueue thread crash
static bool        g_SkipPlayerCJGuard        = true; // Never block base CJ (ID 0 / HD player.img)
static bool        g_EnableDffValidate        = true;
static bool        g_EnableAutoBlacklist      = true;
static bool        g_EnableLiveSwap           = true;

// [Logging]
static bool        g_EnableLogging            = true;
static bool        g_LogPedIdeID              = true;
static bool        g_LogRedirects             = true;
static bool        g_LogSpecialRequests       = true;
static uint32_t    g_LogVBufAboveKB           = 900;
static bool        g_EnableHudMessages        = true;

// --- Resolved Paths ---
static std::string g_ConfigDir;
static std::string g_ExtraDir;      // <ConfigDir>/<SubFolderName> (default: configs/ARYANY)
static std::string g_LogFilePath;   // configs/ARYANY/missing_models.log
static std::string g_BadListPath;   // configs/ARYANY/bad_models.txt
static std::string g_RedirectPath;  // configs/ARYANY/ped_redirect.txt or configs/ped_redirect.txt
static std::string g_DefaultFallback = "wfybe";
static std::vector<std::string> g_BaseDirs;

// --- Data Maps ---
struct ImgEntry {
    uint32_t packedOffset;
    uint16_t streamingSize;
    bool     isCustom;
};

struct PedInfo {
    std::string origName;
    std::string finalName;
};

static std::unordered_map<std::string, std::string> g_RedirectMap;
static std::unordered_map<std::string, ImgEntry>    g_ImgDffMap;
static std::unordered_map<int, PedInfo>             g_PedIdToInfo;
static std::unordered_map<std::string, int>         g_PedNameToId;
static std::unordered_set<std::string>              g_LoggedKeys;
static std::unordered_set<std::string>              g_BadModels;
static std::unordered_map<std::string, std::string> g_BadReasons;

// Runtime auto-detected CEntity::m_nModelIndex offset (NEVER hardcoded to 0x22!)
static int g_ModelIndexOffset    = -1;
static int g_ModelOffCandidate   = -1;
static int g_ModelOffConfirmCnt  = 0;

// Active model tracking (Special slots 1..10 <-> 290..299 | Cutscene slots 0..19 <-> 300..319)
static std::string g_SpecialSlotToName[12];
static std::string g_CutsceneSlotToName[24];
static std::string g_CurrSpecialOrig;
static std::string g_CurrSpecialTarget;
static std::string g_LastSpecialModel;
static std::string g_LastCutsceneModel;
static std::string g_CurrRenderModel;
static uint16_t    g_CurrRenderModelId = 0xFFFFu;
static bool        g_CurrRenderIsCJ    = false;

static int      g_InPedRender       = 0;
static int      g_InCutsceneRender  = 0;
static int      g_InOpenGLInstance  = 0;
static bool     g_InLiveSwap        = false;
static bool     g_VBufOverflowHit   = false;
static uint32_t g_VBufOverflowBytes = 0;
static uint32_t g_LastVBufAttempt   = 0;

// --- Async-Signal-Safe SIGSEGV / SIGBUS Crash-Catcher ---
static constexpr int MAX_JUMP_DEPTH = 12;
static sigjmp_buf               g_JumpStack[MAX_JUMP_DEPTH];
static volatile sig_atomic_t    g_JumpDepth       = 0;
static volatile pid_t           g_GuardTid        = 0;
static volatile sig_atomic_t    g_CaughtSignal    = 0;
static void* volatile           g_CaughtFaultAddr = nullptr;
static bool                     g_SigInstalled    = false;
static uint32_t                 g_SigVerifyTick   = 0;
static struct sigaction         g_PrevSigSegv     = {};
static struct sigaction         g_PrevSigBus      = {};

// --- Engine Pointers ---
static void** ms_pExtraObjectsDir = nullptr;
static char*  StorageRootBuffer   = nullptr;
static void  (*Hud_SetHelpMessage)(const char*, uint16_t*, bool, bool, bool, uint32_t) = nullptr;
static void  (*CStreaming_LoadAllRequestedModels)(bool) = nullptr;
static void  (*CEntity_DeleteRwObject)(void*)           = nullptr;
static void* (*FindPlayerPed_Fn)(int)                   = nullptr;

// Forward declarations for hooked originals
static void (*RequestModel)(int, int)             = nullptr;
static void (*PedSetModelIndex)(void*, unsigned)  = nullptr;
static void WriteLogRaw(const std::string& line);

// --- Async-signal-safe thread ID ---
static inline pid_t GetCurrentTid() {
    return (pid_t)syscall(SYS_gettid);
}

// --- Signal Handler (Runs FIRST in signal chain when inside guarded ped/cutscene calls) ---
static void PedCrashSignalHandler(int sig, siginfo_t* info, void* uctx) {
    if (g_EnableCrashCatcher && g_JumpDepth > 0 && GetCurrentTid() == g_GuardTid) {
        g_CaughtSignal    = sig;
        g_CaughtFaultAddr = info ? info->si_addr : nullptr;
        int idx = (int)g_JumpDepth - 1;
        if (idx >= 0 && idx < MAX_JUMP_DEPTH) {
            siglongjmp(g_JumpStack[idx], 1);
        }
    }

    struct sigaction* prev = (sig == SIGBUS) ? &g_PrevSigBus : &g_PrevSigSegv;
    if ((prev->sa_flags & SA_SIGINFO) && prev->sa_sigaction && prev->sa_sigaction != PedCrashSignalHandler) {
        prev->sa_sigaction(sig, info, uctx);
    } else if (prev->sa_handler && prev->sa_handler != SIG_DFL && prev->sa_handler != SIG_IGN) {
        prev->sa_handler(sig);
    } else {
        signal(sig, SIG_DFL);
        raise(sig);
    }
}

static void EnsureSignalHandlerInstalled(bool forceVerify) {
    if (!g_EnableCrashCatcher) return;

    if (g_SigInstalled && !forceVerify) {
        if ((++g_SigVerifyTick & 0x3FFu) != 1u) return;
    }

    struct sigaction curSegv;
    memset(&curSegv, 0, sizeof(curSegv));
    if (sigaction(SIGSEGV, nullptr, &curSegv) == 0 && curSegv.sa_sigaction == PedCrashSignalHandler) {
        g_SigInstalled = true;
        return;
    }

    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = PedCrashSignalHandler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = SA_SIGINFO;

    struct sigaction oldSegv, oldBus;
    memset(&oldSegv, 0, sizeof(oldSegv));
    memset(&oldBus,  0, sizeof(oldBus));
    if (sigaction(SIGSEGV, &sa, &oldSegv) == 0 && oldSegv.sa_sigaction != PedCrashSignalHandler) {
        g_PrevSigSegv = oldSegv;
    }
    if (sigaction(SIGBUS, &sa, &oldBus) == 0 && oldBus.sa_sigaction != PedCrashSignalHandler) {
        g_PrevSigBus = oldBus;
    }

    if (!g_SigInstalled) {
        g_SigInstalled = true;
        WriteLogRaw("[SIGGUARD] SIGSEGV/SIGBUS crash-catcher armed on top of signal chain");
    } else {
        WriteLogRaw("[SIGGUARD] Re-armed SIGSEGV/SIGBUS catcher on top (overwritten by another mod)");
    }
}

// --- Utils ---
static std::string ToLower(std::string s) {
    for (char& c : s) c = (char)std::tolower((unsigned char)c);
    return s;
}

static bool EndsWith(const std::string& s, const char* suffix) {
    size_t slen = strlen(suffix);
    return s.size() >= slen && s.compare(s.size() - slen, slen, suffix) == 0;
}

static std::string StripDff(std::string s) {
    s = ToLower(s);
    if (s.size() > 4 && s.compare(s.size() - 4, 4, ".dff") == 0) {
        return s.substr(0, s.size() - 4);
    }
    return s;
}

static std::string Trim(const std::string& s) {
    size_t start = 0;
    while (start < s.size() && std::isspace((unsigned char)s[start])) start++;
    size_t end = s.size();
    while (end > start && std::isspace((unsigned char)s[end - 1])) end--;
    return s.substr(start, end - start);
}

static bool FileExists(const std::string& path) {
    FILE* f = fopen(path.c_str(), "rb");
    if (f) {
        fclose(f);
        return true;
    }
    return false;
}

static void EnsureDirExists(const std::string& path) {
    if (path.empty()) return;
    mkdir(path.c_str(), 0777);
}

static std::string SanitizeFolderName(const std::string& raw) {
    std::string out;
    for (char c : raw) {
        if (std::isalnum((unsigned char)c) || c == '_' || c == '-') {
            out.push_back(c);
        }
    }
    return out.empty() ? "ARYANY" : out;
}

static bool IsReservedPedSlot(int id, const std::string& lowName) {
    if (id <= 0 || (id >= 290 && id <= 319)) return true;
    if (lowName == "null" || lowName == "player") return true;
    if (lowName.size() >= 7 && lowName.compare(0, 7, "special") == 0) return true;
    return false;
}

static bool IsSafeFallbackName(const std::string& name) {
    return name.empty() || name == g_DefaultFallback || name == "male01" || name == "player";
}

static void WriteLogRaw(const std::string& line) {
    if (!g_EnableLogging || g_LogFilePath.empty()) return;
    FILE* f = fopen(g_LogFilePath.c_str(), "a");
    if (f) {
        fprintf(f, "%s\n", line.c_str());
        fflush(f);
        fclose(f);
    }
}

static void LogOnce(const std::string& key, const std::string& line) {
    if (!g_EnableLogging) return;
    if (g_LoggedKeys.find(key) != g_LoggedKeys.end()) return;
    g_LoggedKeys.insert(key);
    WriteLogRaw(line);
}

static void ShowHudMsg(const std::string& msg) {
    if (!g_EnableHudMessages || !Hud_SetHelpMessage) return;
    uint16_t u16[256];
    size_t len = msg.size() < 255 ? msg.size() : 255;
    for (size_t i = 0; i < len; ++i) {
        u16[i] = (uint8_t)msg[i];
    }
    u16[len] = 0;
    Hud_SetHelpMessage("PR_MSG", u16, true, false, false, 0);
}

static bool IsBadModel(const std::string& name) {
    return !name.empty() && g_BadModels.find(name) != g_BadModels.end();
}

static void AddBadModel(const std::string& rawName, const std::string& reason, bool persistToFile) {
    std::string name = StripDff(rawName);
    if (IsSafeFallbackName(name)) return;

    bool isNew = (g_BadModels.find(name) == g_BadModels.end());
    g_BadModels.insert(name);
    if (!reason.empty()) g_BadReasons[name] = reason;

    if (isNew && persistToFile && g_EnableAutoBlacklist && !g_BadListPath.empty()) {
        EnsureDirExists(g_ExtraDir);
        FILE* f = fopen(g_BadListPath.c_str(), "a");
        if (f) {
            fprintf(f, "%s # %s\n", name.c_str(), reason.c_str());
            fflush(f);
            fclose(f);
        }
    }
}

static std::string ResolveRedirect(const std::string& name) {
    std::string cur = name;
    if (g_EnableRedirect) {
        for (int hop = 0; hop < 5; ++hop) {
            auto it = g_RedirectMap.find(cur);
            if (it == g_RedirectMap.end() || it->second == cur) break;
            cur = it->second;
        }
    }
    return cur;
}

static int GetFallbackPedModelId() {
    auto it = g_PedNameToId.find(g_DefaultFallback);
    if (it != g_PedNameToId.end()) {
        return it->second;
    }
    auto em = g_PedNameToId.find("male01");
    if (em != g_PedNameToId.end()) return em->second;
    return 7; // male01 fallback
}

// --- RenderWare DFF Header Validator (for custom.img) ---
static bool ValidateDffHeader(FILE* fp, uint32_t offsetSectors, uint16_t sizeSectors, std::string& outReason) {
    if (!fp || sizeSectors == 0) {
        outReason = "EMPTY_ENTRY";
        return false;
    }

    uint64_t baseOff = (uint64_t)offsetSectors * 2048ULL;
    uint64_t endOff  = baseOff + (uint64_t)sizeSectors * 2048ULL;
    if (endOff > 0x7FFFFFFFULL || fseek(fp, (long)baseOff, SEEK_SET) != 0) return true;

    uint32_t rootHdr[3] = {0, 0, 0};
    if (fread(rootHdr, 4, 3, fp) != 3) {
        outReason = "CORRUPT_EOF";
        return false;
    }
    if (rootHdr[0] != 0x10u) {
        outReason = "CORRUPT_HEADER";
        return false;
    }

    uint64_t clumpEnd = baseOff + 12ULL + (uint64_t)rootHdr[1];
    if (clumpEnd > endOff) clumpEnd = endOff;

    uint64_t pos = baseOff + 12ULL;
    while (pos + 12ULL <= clumpEnd) {
        if (fseek(fp, (long)pos, SEEK_SET) != 0) break;
        uint32_t ch[3] = {0, 0, 0};
        if (fread(ch, 4, 3, fp) != 3) break;
        uint32_t ctype = ch[0];
        uint32_t csize = ch[1];
        uint64_t nextPos = pos + 12ULL + (uint64_t)csize;

        if (ctype == 0x1Au) {
            uint64_t gpos = pos + 12ULL;
            uint64_t gend = nextPos <= clumpEnd ? nextPos : clumpEnd;

            if (gpos + 12ULL <= gend && fseek(fp, (long)gpos, SEEK_SET) == 0) {
                uint32_t sh[3] = {0, 0, 0};
                if (fread(sh, 4, 3, fp) == 3 && sh[0] == 0x01u) {
                    gpos += 12ULL + (uint64_t)sh[1];
                }
            }

            while (gpos + 12ULL <= gend) {
                if (fseek(fp, (long)gpos, SEEK_SET) != 0) break;
                uint32_t gh[3] = {0, 0, 0};
                if (fread(gh, 4, 3, fp) != 3) break;
                uint64_t gNext = gpos + 12ULL + (uint64_t)gh[1];

                if (gh[0] == 0x0Fu && gpos + 40ULL <= gend) {
                    uint32_t gsHdr[3] = {0, 0, 0};
                    uint32_t gsData[4] = {0, 0, 0, 0};
                    if (fread(gsHdr, 4, 3, fp) == 3 && gsHdr[0] == 0x01u && fread(gsData, 4, 4, fp) == 4) {
                        uint32_t numVerts = gsData[2];
                        if (numVerts == 0) {
                            outReason = "ZERO_VERTS";
                            return false;
                        }
                        if (numVerts > 65535u) {
                            outReason = "VERTS_OVER_65K:" + std::to_string(numVerts);
                            return false;
                        }
                    }
                }
                if (gNext <= gpos) break;
                gpos = gNext;
            }
            break;
        }
        if (nextPos <= pos) break;
        pos = nextPos;
    }
    return true;
}

static FILE* OpenCaseInsensitive(const std::string& baseDir, const std::string& relPath) {
    std::string full = baseDir + "/" + relPath;
    FILE* fp = fopen(full.c_str(), "rb");
    if (fp) return fp;

    std::string fullLow = baseDir + "/" + ToLower(relPath);
    fp = fopen(fullLow.c_str(), "rb");
    if (fp) return fp;

    std::string curr = baseDir;
    size_t pos = 0;
    while (pos < relPath.size()) {
        size_t slash = relPath.find('/', pos);
        std::string part = (slash == std::string::npos) ? relPath.substr(pos) : relPath.substr(pos, slash - pos);
        pos = (slash == std::string::npos) ? relPath.size() : slash + 1;
        if (part.empty()) continue;

        DIR* dir = opendir(curr.c_str());
        if (!dir) return nullptr;

        std::string matched;
        struct dirent* ent;
        while ((ent = readdir(dir)) != nullptr) {
            if (strcasecmp(ent->d_name, part.c_str()) == 0) {
                matched = ent->d_name;
                break;
            }
        }
        closedir(dir);

        if (matched.empty()) return nullptr;
        curr += "/" + matched;
    }
    return fopen(curr.c_str(), "rb");
}

static void BuildBaseDirs() {
    g_BaseDirs.clear();
    g_BaseDirs.push_back("/storage/emulated/0/Android_unprotected/data/com.rockstargames.gtasa/files");

    std::string cfg = g_ConfigDir;
    while (!cfg.empty() && (cfg.back() == '/' || cfg.back() == '\\')) cfg.pop_back();
    size_t lastSlash = cfg.find_last_of('/');
    if (lastSlash != std::string::npos) {
        g_BaseDirs.push_back(cfg.substr(0, lastSlash) + "/files");
    }

    if (StorageRootBuffer && StorageRootBuffer[0] != '\0') {
        std::string sr = StorageRootBuffer;
        while (!sr.empty() && (sr.back() == '/' || sr.back() == '\\')) sr.pop_back();
        if (!sr.empty()) g_BaseDirs.push_back(sr);
    }

    const char* dataPath = aml->GetDataPath();
    if (dataPath && dataPath[0] != '\0') {
        std::string dp = dataPath;
        while (!dp.empty() && dp.back() == '/') dp.pop_back();
        g_BaseDirs.push_back(dp);
    }

    g_BaseDirs.push_back("/storage/emulated/0/Android/data/com.rockstargames.gtasa/files");
}

// Parse data/peds.ide directly so MINFO.BIN cache never leaves g_PedIdToInfo/g_PedNameToId empty!
static void PreloadPedsIdeFallback() {
    if (g_BaseDirs.empty()) BuildBaseDirs();

    FILE* fp = nullptr;
    for (const std::string& base : g_BaseDirs) {
        fp = OpenCaseInsensitive(base, "data/peds.ide");
        if (fp) break;
    }
    if (!fp) {
        WriteLogRaw("[PEDS.IDE] Not found in files/data/peds.ide (relying on LoadPedObject hook)");
        return;
    }

    bool inPeds = false;
    int loaded = 0;
    char buf[512];
    while (fgets(buf, sizeof(buf), fp)) {
        std::string line = Trim(buf);
        if (line.empty() || line[0] == '#') continue;
        std::string low = ToLower(line);
        if (low == "peds") { inPeds = true; continue; }
        if (low == "end")  { inPeds = false; continue; }
        if (!inPeds) continue;

        int id = -1;
        char modelBuf[64] = {0};
        char txdBuf[64]   = {0};
        if (sscanf(line.c_str(), " %d , %63[^, \t] , %63[^, \t]", &id, modelBuf, txdBuf) >= 3) {
            std::string origModel  = ToLower(modelBuf);
            if (IsReservedPedSlot(id, origModel)) continue;
            std::string finalModel = g_EnableRegularPedRedirect ? ResolveRedirect(origModel) : origModel;
            if (IsBadModel(finalModel) && !IsSafeFallbackName(finalModel)) {
                finalModel = g_DefaultFallback;
            }
            if (g_PedIdToInfo.find(id) == g_PedIdToInfo.end()) {
                g_PedIdToInfo[id] = { origModel, finalModel };
            }
            if (g_PedNameToId.find(origModel) == g_PedNameToId.end()) {
                g_PedNameToId[origModel] = id;
            }
            loaded++;
        }
    }
    fclose(fp);
    WriteLogRaw("[PEDS.IDE] Preloaded " + std::to_string(loaded) + " peds (Fallback '" +
                g_DefaultFallback + "' -> ID " + std::to_string(GetFallbackPedModelId()) + ")");
}

static void WriteFullIni(const std::string& iniPath) {
    FILE* f = fopen(iniPath.c_str(), "w");
    if (!f) return;
    fprintf(f,
        "# PedRedirect v2.6 Configuration\n"
        "# Extra files (logs, bad_models.txt, optional ped_redirect.txt) are stored in configs/%s/\n\n"
        "[General]\n"
        "EnableRedirect = %d\n"
        "EnableRegularPedRedirect = %d\n"
        "EnableSpecialRedirect = %d\n"
        "EnableCutsceneRedirect = %d\n"
        "EnableMissingFallback = %d\n"
        "SubFolder = %s\n\n"
        "[CrashGuard]\n"
        "EnableCrashCatcher = %d\n"
        "EnableVBufGuard = %d\n"
        "MaxVBufKB = %u\n"
        "SafeVBufCap = %d\n"
        "SkipPlayerCJGuard = %d\n"
        "EnableDffValidate = %d\n"
        "EnableAutoBlacklist = %d\n"
        "EnableLiveSwap = %d\n\n"
        "[Logging]\n"
        "EnableLogging = %d\n"
        "LogPedIdeID = %d\n"
        "LogRedirects = %d\n"
        "LogSpecialRequests = %d\n"
        "LogVBufAboveKB = %u\n"
        "EnableHudMessages = %d\n",
        g_SubFolderName.c_str(),
        g_EnableRedirect ? 1 : 0,
        g_EnableRegularPedRedirect ? 1 : 0,
        g_EnableSpecialRedirect ? 1 : 0,
        g_EnableCutsceneRedirect ? 1 : 0,
        g_EnableMissingFallback ? 1 : 0,
        g_SubFolderName.c_str(),
        g_EnableCrashCatcher ? 1 : 0,
        g_EnableVBufGuard ? 1 : 0,
        g_MaxVBufKB,
        g_SafeVBufCap ? 1 : 0,
        g_SkipPlayerCJGuard ? 1 : 0,
        g_EnableDffValidate ? 1 : 0,
        g_EnableAutoBlacklist ? 1 : 0,
        g_EnableLiveSwap ? 1 : 0,
        g_EnableLogging ? 1 : 0,
        g_LogPedIdeID ? 1 : 0,
        g_LogRedirects ? 1 : 0,
        g_LogSpecialRequests ? 1 : 0,
        g_LogVBufAboveKB,
        g_EnableHudMessages ? 1 : 0
    );
    fclose(f);
}

static void LoadIniSettings() {
    std::string iniPath = g_ConfigDir + "/PedRedirect.ini";
    FILE* f = fopen(iniPath.c_str(), "r");
    if (!f) {
        WriteFullIni(iniPath);
        return;
    }

    bool hasV25Keys = false;
    char buf[256];
    while (fgets(buf, sizeof(buf), f)) {
        std::string line = Trim(buf);
        if (line.empty() || line[0] == ';' || line[0] == '#' || line[0] == '[') continue;
        size_t eq = line.find('=');
        if (eq == std::string::npos) continue;

        std::string key = ToLower(Trim(line.substr(0, eq)));
        std::string val = Trim(line.substr(eq + 1));
        int num = atoi(val.c_str());

        if (key == "enableredirect")                  g_EnableRedirect           = (num != 0);
        else if (key == "enableregularpedredirect")   g_EnableRegularPedRedirect = (num != 0);
        else if (key == "enablespecialredirect")      g_EnableSpecialRedirect    = (num != 0);
        else if (key == "enablecutsceneredirect")     g_EnableCutsceneRedirect   = (num != 0);
        else if (key == "enablemissingfallback")      g_EnableMissingFallback    = (num != 0);
        else if (key == "subfolder")                  g_SubFolderName            = SanitizeFolderName(val);
        else if (key == "enablecrashcatcher")         g_EnableCrashCatcher       = (num != 0);
        else if (key == "enablevbufguard")            g_EnableVBufGuard          = (num != 0);
        else if (key == "maxvbufkb")                  { if (num >= 512 && num <= 8192) g_MaxVBufKB = (uint32_t)num; }
        else if (key == "safevbufcap")                { g_SafeVBufCap              = (num != 0); hasV25Keys = true; }
        else if (key == "skipplayercjguard")          g_SkipPlayerCJGuard        = (num != 0);
        else if (key == "enabledffvalidate")          g_EnableDffValidate        = (num != 0);
        else if (key == "enableautoblacklist")        g_EnableAutoBlacklist      = (num != 0);
        else if (key == "enableliveswap")             g_EnableLiveSwap           = (num != 0);
        else if (key == "enablelogging" || key == "enablemissinglog") g_EnableLogging = (num != 0);
        else if (key == "logpedideid")                g_LogPedIdeID              = (num != 0);
        else if (key == "logredirects")               g_LogRedirects             = (num != 0);
        else if (key == "logspecialrequests")         g_LogSpecialRequests       = (num != 0);
        else if (key == "logvbufabovekb")             { if (num >= 0 && num <= 8192) g_LogVBufAboveKB = (uint32_t)num; }
        else if (key == "enablehudmessages")          g_EnableHudMessages        = (num != 0);
    }
    fclose(f);

    if (g_SafeVBufCap && g_MaxVBufKB > 1000u) {
        g_MaxVBufKB = 990u;
    }

    if (!hasV25Keys) {
        WriteFullIni(iniPath);
    }
}

static void LoadRedirectList() {
    std::string subTxt  = g_ExtraDir  + "/ped_redirect.txt";
    std::string rootTxt = g_ConfigDir + "/ped_redirect.txt";

    if (FileExists(subTxt)) {
        g_RedirectPath = subTxt;
    } else if (FileExists(rootTxt)) {
        g_RedirectPath = rootTxt;
    } else {
        EnsureDirExists(g_ExtraDir);
        g_RedirectPath = subTxt;
        FILE* f = fopen(g_RedirectPath.c_str(), "w");
        if (f) {
            fprintf(f,
                "default=wfybe\n"
                "# Format: original_model=replacement_model (lowercase)\n"
            );
            fclose(f);
        }
        return;
    }

    FILE* f = fopen(g_RedirectPath.c_str(), "r");
    if (!f) return;

    char buf[256];
    while (fgets(buf, sizeof(buf), f)) {
        std::string line = Trim(buf);
        if (line.empty() || line[0] == '#' || line[0] == ';') continue;
        size_t eq = line.find('=');
        if (eq == std::string::npos) continue;

        std::string orig = StripDff(Trim(line.substr(0, eq)));
        std::string repl = StripDff(Trim(line.substr(eq + 1)));
        if (orig.empty() || repl.empty()) continue;

        if (orig == "default") {
            g_DefaultFallback = repl;
        } else {
            g_RedirectMap[orig] = repl;
        }
    }
    fclose(f);
}

static void ReadBadModelsFile(const std::string& path) {
    FILE* f = fopen(path.c_str(), "r");
    if (!f) return;

    char buf[256];
    while (fgets(buf, sizeof(buf), f)) {
        std::string line = Trim(buf);
        if (line.empty() || line[0] == '#' || line[0] == ';') continue;
        size_t commentPos = line.find('#');
        std::string reason = "BLACKLISTED";
        if (commentPos != std::string::npos) {
            reason = Trim(line.substr(commentPos + 1));
            line = Trim(line.substr(0, commentPos));
        }
        std::string name = StripDff(line);
        if (!name.empty() && !IsSafeFallbackName(name)) {
            g_BadModels.insert(name);
            g_BadReasons[name] = reason;
        }
    }
    fclose(f);
}

static void LoadBadModelsList() {
    EnsureDirExists(g_ExtraDir);
    g_BadListPath = g_ExtraDir + "/bad_models.txt";

    if (!FileExists(g_BadListPath)) {
        FILE* f = fopen(g_BadListPath.c_str(), "w");
        if (f) {
            fprintf(f,
                "# Auto-generated by PedRedirect v2.6 Crash-Guard\n"
                "# Models listed here automatically fallback to default\n"
            );
            fclose(f);
        }
        std::string legacyBad = g_ConfigDir + "/bad_models.txt";
        if (FileExists(legacyBad)) {
            ReadBadModelsFile(legacyBad);
            for (const std::string& m : g_BadModels) {
                FILE* fa = fopen(g_BadListPath.c_str(), "a");
                if (fa) {
                    std::string r = g_BadReasons.count(m) ? g_BadReasons[m] : "IMPORTED";
                    fprintf(fa, "%s # %s\n", m.c_str(), r.c_str());
                    fclose(fa);
                }
            }
        }
        return;
    }

    ReadBadModelsFile(g_BadListPath);
}

// --- Safe Model Index Reader (uses runtime auto-detected offset ONLY!) ---
static uint16_t GetEntityModelId(void* entity) {
    if (!entity || g_ModelIndexOffset < 0) return 0xFFFFu;
    return *(uint16_t*)((uintptr_t)entity + (uintptr_t)g_ModelIndexOffset);
}

static bool IsEntityBaseCJ(void* entity, uint16_t modelId) {
    if (modelId == 0) return true;
    if (g_ModelIndexOffset < 0 && FindPlayerPed_Fn && entity == FindPlayerPed_Fn(-1)) {
        // Before offset is detected, protect player ped if no special skin is active
        return g_LastSpecialModel.empty() || g_LastSpecialModel == "player";
    }
    return false;
}

// STRICT resolver: NEVER leaks g_LastSpecialModel onto regular street peds or base CJ!
static std::string GetModelNameFromEntity(void* entity, bool isCutscene) {
    if (!entity) return "";
    uint16_t modelId = GetEntityModelId(entity);
    if (modelId == 0xFFFFu) return "";

    if (modelId == 0) return "player";

    if (modelId >= 290 && modelId <= 299) {
        int slot = (int)modelId - 289;
        if (!g_SpecialSlotToName[slot].empty()) return g_SpecialSlotToName[slot];
        return g_LastSpecialModel;
    }

    if (modelId >= 300 && modelId <= 319) {
        int csIdx = (int)modelId - 300;
        if (csIdx >= 0 && csIdx < 24 && !g_CutsceneSlotToName[csIdx].empty()) {
            return g_CutsceneSlotToName[csIdx];
        }
        return g_LastCutsceneModel;
    }

    auto it = g_PedIdToInfo.find((int)modelId);
    if (it != g_PedIdToInfo.end()) {
        return it->second.finalName;
    }

    (void)isCutscene;
    return "";
}

static bool ServeFallbackDff(const std::string& origName, const std::string& logPrefix,
                             const std::string& hudReason, uint32_t& outOffset, uint32_t& outSize) {
    if (!g_EnableMissingFallback) return false;

    if (!g_DefaultFallback.empty()) {
        auto fb = g_ImgDffMap.find(g_DefaultFallback);
        if (fb != g_ImgDffMap.end()) {
            outOffset = fb->second.packedOffset;
            outSize   = fb->second.streamingSize;
            LogOnce("FB_" + origName, logPrefix + " -> Fallback loaded: " + g_DefaultFallback);
            ShowHudMsg(hudReason + ": " + origName + " -> " + g_DefaultFallback);
            return true;
        }
    }

    auto em = g_ImgDffMap.find("male01");
    if (em != g_ImgDffMap.end()) {
        outOffset = em->second.packedOffset;
        outSize   = em->second.streamingSize;
        LogOnce("FB_" + origName, logPrefix + " -> Default '" + g_DefaultFallback + "' missing! Loaded emergency: male01");
        ShowHudMsg(hudReason + ": " + origName + " -> male01");
        return true;
    }

    LogOnce("FB_" + origName, logPrefix + " -> Default '" + g_DefaultFallback + "' also missing!");
    ShowHudMsg(hudReason + ": " + origName + " (No fallback!)");
    return false;
}

static void HandleCaughtModelCrash(const char* phase, bool fromSignal, uint32_t vbufBytes) {
    std::string suspect = g_CurrRenderModel;
    if (suspect.empty() && g_CurrRenderModelId >= 290 && g_CurrRenderModelId <= 299) {
        suspect = g_LastSpecialModel;
    } else if (suspect.empty() && g_CurrRenderModelId >= 300 && g_CurrRenderModelId <= 319) {
        int csIdx = (int)g_CurrRenderModelId - 300;
        if (csIdx >= 0 && csIdx < 24 && !g_CutsceneSlotToName[csIdx].empty()) {
            suspect = g_CutsceneSlotToName[csIdx];
        } else {
            suspect = g_LastCutsceneModel;
        }
    }

    uint32_t kb = vbufBytes / 1024u;
    char detail[256];
    if (fromSignal) {
        snprintf(detail, sizeof(detail), "SIG%d_%s_ADDR:%p_VBUF:%uKB",
            (int)g_CaughtSignal, phase, (void*)g_CaughtFaultAddr, kb);
    } else {
        snprintf(detail, sizeof(detail), "VBUF_OVERFLOW:%uKB", kb);
    }

    if (!suspect.empty() && !IsSafeFallbackName(suspect)) {
        AddBadModel(suspect, detail, true);
        char logBuf[512];
        snprintf(logBuf, sizeof(logBuf),
            "[CRASH SAVED] Model: '%s' (ID: %u) | Phase: %s | Reason: %s -> Blacklisted & Fallback: %s",
            suspect.c_str(), (unsigned)g_CurrRenderModelId, phase, detail, g_DefaultFallback.c_str());
        LogOnce("CRASH_" + suspect, logBuf);
        ShowHudMsg("Crash Saved: " + suspect + " -> " + g_DefaultFallback);
    } else {
        char logBuf[512];
        snprintf(logBuf, sizeof(logBuf),
            "[CRASH SAVED] Protected/Unknown model '%s' (ID: %u) | Phase: %s | Reason: %s",
            suspect.c_str(), (unsigned)g_CurrRenderModelId, phase, detail);
        LogOnce("CRASH_FB_" + std::to_string(g_CurrRenderModelId) + "_" + std::string(phase), logBuf);
        ShowHudMsg("Crash Saved! (" + std::string(phase) + ")");
    }
}

// --- POD Crash-Guarded Trampolines (ZERO C++ objects on sigsetjmp stack frame!) ---
static bool GuardedCallVoid1(void (*fn)(void*), void* arg) {
    if (!g_EnableCrashCatcher || g_JumpDepth >= MAX_JUMP_DEPTH) {
        fn(arg);
        return true;
    }
    EnsureSignalHandlerInstalled(false);
    int idx = (int)g_JumpDepth;
    g_GuardTid = GetCurrentTid();
    if (sigsetjmp(g_JumpStack[idx], 1) == 0) {
        g_JumpDepth = idx + 1;
        fn(arg);
        g_JumpDepth = idx;
        return true;
    } else {
        g_JumpDepth = idx;
        return false;
    }
}

static bool GuardedCallPtr1(void* (*fn)(void*), void* arg, void** outRet) {
    if (!g_EnableCrashCatcher || g_JumpDepth >= MAX_JUMP_DEPTH) {
        *outRet = fn(arg);
        return true;
    }
    EnsureSignalHandlerInstalled(false);
    int idx = (int)g_JumpDepth;
    g_GuardTid = GetCurrentTid();
    if (sigsetjmp(g_JumpStack[idx], 1) == 0) {
        g_JumpDepth = idx + 1;
        *outRet = fn(arg);
        g_JumpDepth = idx;
        return true;
    } else {
        g_JumpDepth = idx;
        *outRet = nullptr;
        return false;
    }
}

static bool GuardedCallVisSort(bool (*fn)(void*, float), void* entity, float dist, bool* outRet) {
    if (!g_EnableCrashCatcher || g_JumpDepth >= MAX_JUMP_DEPTH) {
        *outRet = fn(entity, dist);
        return true;
    }
    EnsureSignalHandlerInstalled(false);
    int idx = (int)g_JumpDepth;
    g_GuardTid = GetCurrentTid();
    if (sigsetjmp(g_JumpStack[idx], 1) == 0) {
        g_JumpDepth = idx + 1;
        *outRet = fn(entity, dist);
        g_JumpDepth = idx;
        return true;
    } else {
        g_JumpDepth = idx;
        *outRet = false;
        return false;
    }
}

static bool GuardedCallOglInst(
    void* (*fn)(void*, void*, void**, void*, int, void*),
    void* a1, void* a2, void** a3, void* a4, int a5, void* a6,
    void** outRet
) {
    if (!g_EnableCrashCatcher || g_JumpDepth >= MAX_JUMP_DEPTH) {
        *outRet = fn(a1, a2, a3, a4, a5, a6);
        return true;
    }
    EnsureSignalHandlerInstalled(false);
    int idx = (int)g_JumpDepth;
    g_GuardTid = GetCurrentTid();
    if (sigsetjmp(g_JumpStack[idx], 1) == 0) {
        g_JumpDepth = idx + 1;
        *outRet = fn(a1, a2, a3, a4, a5, a6);
        g_JumpDepth = idx;
        return true;
    } else {
        g_JumpDepth = idx;
        *outRet = nullptr;
        return false;
    }
}

static bool GuardedSetModel(void* ped, uint16_t expectedCurId, unsigned int newId) {
    if (g_ModelIndexOffset < 0 || !PedSetModelIndex) return false;

    // Double-check verified offset actually holds expectedCurId before touching it!
    uint16_t* pModelIdx = (uint16_t*)((uintptr_t)ped + (uintptr_t)g_ModelIndexOffset);
    if (*pModelIdx != expectedCurId) return false;

    if (!g_EnableCrashCatcher || g_JumpDepth >= MAX_JUMP_DEPTH) {
        if (CEntity_DeleteRwObject) CEntity_DeleteRwObject(ped);
        *pModelIdx = 0xFFFFu;
        PedSetModelIndex(ped, newId);
        return true;
    }
    EnsureSignalHandlerInstalled(false);
    int idx = (int)g_JumpDepth;
    g_GuardTid = GetCurrentTid();
    if (sigsetjmp(g_JumpStack[idx], 1) == 0) {
        g_JumpDepth = idx + 1;
        if (CEntity_DeleteRwObject) CEntity_DeleteRwObject(ped);
        *pModelIdx = 0xFFFFu;
        PedSetModelIndex(ped, newId);
        g_JumpDepth = idx;
        return true;
    } else {
        g_JumpDepth = idx;
        return false;
    }
}

static void TryLiveSwapBadPed(void* ped) {
    if (!g_EnableLiveSwap || g_InLiveSwap || !ped || g_ModelIndexOffset < 0 || !PedSetModelIndex || !RequestModel) return;

    uint16_t modelId = GetEntityModelId(ped);
    if (modelId == 0 || modelId == 0xFFFFu) return; // Never swap base CJ (ID 0) or unknown!

    int fbId = GetFallbackPedModelId();
    if (fbId <= 0 || (int)modelId == fbId) return;

    std::string modelName = GetModelNameFromEntity(ped, false);
    if (modelName.empty() || !IsBadModel(modelName) || IsSafeFallbackName(modelName)) return;

    g_InLiveSwap = true;

    RequestModel(fbId, 0);
    if (CStreaming_LoadAllRequestedModels) {
        CStreaming_LoadAllRequestedModels(false);
    }

    if (GuardedSetModel(ped, modelId, (unsigned int)fbId)) {
        if (modelId >= 290 && modelId <= 299) {
            int slot = (int)modelId - 289;
            if (slot >= 1 && slot <= 10) {
                g_SpecialSlotToName[slot] = g_DefaultFallback;
            }
        }
        LogOnce("SWAP_" + modelName + "_" + std::to_string(modelId),
            "[LIVE SWAP] Swapped crashed ped '" + modelName + "' (ID: " + std::to_string(modelId) +
            ") -> " + g_DefaultFallback + " (ID: " + std::to_string(fbId) + ")");
    }

    g_InLiveSwap = false;
}

// --- HOOK 0: CPed::SetModelIndex (Auto-detect exact CEntity::m_nModelIndex offset at runtime!) ---
static void HookOf_PedSetModelIndex(void* ped, unsigned int modelIndex) {
    if (g_ModelIndexOffset < 0 && ped && modelIndex >= 7u && modelIndex <= 299u) {
        uint8_t before[0x34];
        memcpy(before, (uint8_t*)ped + 0x14, sizeof(before));

        PedSetModelIndex(ped, modelIndex);

        uint16_t target = (uint16_t)modelIndex;
        int exactOff = -1;
        int candOff  = -1;
        int candCnt  = 0;

        for (int off = 0x14; off <= 0x46; off += 2) {
            uint16_t b = *(uint16_t*)(before + (off - 0x14));
            uint16_t a = *(uint16_t*)((uint8_t*)ped + off);
            if (a == target && b == 0xFFFFu) {
                exactOff = off;
                break;
            }
            if (a == target && b != target) {
                candOff = off;
                candCnt++;
            }
        }

        if (exactOff >= 0) {
            g_ModelIndexOffset = exactOff;
            char msg[128];
            snprintf(msg, sizeof(msg), "[OFFSET] Auto-detected CEntity::m_nModelIndex = 0x%02X (exact 0xFFFF->%u match)",
                g_ModelIndexOffset, (unsigned)target);
            WriteLogRaw(msg);
        } else if (candCnt == 1 && candOff >= 0) {
            if (candOff == g_ModelOffCandidate) {
                if (++g_ModelOffConfirmCnt >= 2) {
                    g_ModelIndexOffset = candOff;
                    char msg[128];
                    snprintf(msg, sizeof(msg), "[OFFSET] Auto-detected CEntity::m_nModelIndex = 0x%02X (2x confirmed)",
                        g_ModelIndexOffset);
                    WriteLogRaw(msg);
                }
            } else {
                g_ModelOffCandidate  = candOff;
                g_ModelOffConfirmCnt = 1;
            }
        }
        return;
    }

    PedSetModelIndex(ped, modelIndex);
}

// --- HOOK 1: Index all valid .dff (with custom.img priority + DFF header validation) ---
#pragma pack(push, 1)
struct RawImgHeader {
    char magic[4];
    uint32_t count;
};
struct RawDirEntry {
    uint32_t offset;
    uint16_t streamingSize;
    uint16_t archiveSize;
    char name[24];
};
#pragma pack(pop)

DECL_HOOKv(LoadCdDirectory, const char* filename, int archiveId) {
    LoadCdDirectory(filename, archiveId);
    if (!filename) return;

    if (g_BaseDirs.empty()) BuildBaseDirs();

    std::string rel = filename;
    for (char& c : rel) if (c == '\\') c = '/';
    while (!rel.empty() && rel[0] == '/') rel.erase(0, 1);

    std::string lowRel = ToLower(rel);
    bool isCustomImg = (lowRel.find("custom.img") != std::string::npos);

    FILE* fp = fopen(rel.c_str(), "rb");
    if (!fp) {
        for (const std::string& base : g_BaseDirs) {
            fp = OpenCaseInsensitive(base, rel);
            if (fp) break;
        }
    }

    if (!fp) {
        WriteLogRaw("[IMG WARN] Could not open: " + std::string(filename) + " (ID " + std::to_string(archiveId) + ")");
        return;
    }

    RawImgHeader hdr;
    int added = 0;
    int badFound = 0;
    if (fread(&hdr, 1, sizeof(hdr), fp) == sizeof(hdr) &&
        memcmp(hdr.magic, "VER2", 4) == 0 && hdr.count < 200000) {

        std::vector<RawDirEntry> entries;
        entries.resize(hdr.count);
        size_t got = fread(entries.data(), sizeof(RawDirEntry), hdr.count, fp);

        for (size_t i = 0; i < got; ++i) {
            RawDirEntry& ent = entries[i];
            if (ent.streamingSize == 0) continue;

            ent.name[23] = '\0';
            std::string fname = ToLower(ent.name);
            size_t len = fname.size();
            if (len > 4 && fname.compare(len - 4, 4, ".dff") == 0) {
                std::string base = fname.substr(0, len - 4);
                auto existing = g_ImgDffMap.find(base);
                if (existing != g_ImgDffMap.end() && existing->second.isCustom && !isCustomImg) {
                    continue;
                }

                if (isCustomImg && g_EnableDffValidate && !IsSafeFallbackName(base)) {
                    std::string reason;
                    if (!ValidateDffHeader(fp, ent.offset, ent.streamingSize, reason)) {
                        AddBadModel(base, reason, false);
                        WriteLogRaw("[DFF GUARD] Unsafe DFF in custom.img: " + base + " (" + reason + ") -> Will fallback to " + g_DefaultFallback);
                        badFound++;
                        continue;
                    }
                }

                ImgEntry ie;
                ie.packedOffset  = (ent.offset & 0x00FFFFFFu) | (((uint32_t)archiveId & 0xFFu) << 24);
                ie.streamingSize = ent.streamingSize;
                ie.isCustom      = isCustomImg;
                g_ImgDffMap[base] = ie;
                added++;
            }
        }
    }
    fclose(fp);
    if (badFound > 0) {
        WriteLogRaw("[IMG INDEXED] " + std::string(filename) + " (ID " + std::to_string(archiveId) + "): " +
                    std::to_string(added) + " DFFs (" + std::to_string(badFound) + " blocked unsafe)");
    } else {
        WriteLogRaw("[IMG INDEXED] " + std::string(filename) + " (ID " + std::to_string(archiveId) + "): " + std::to_string(added) + " DFFs");
    }
}

// --- HOOK 2: Regular Peds (peds.ide) ---
DECL_HOOK(int, LoadPedObject, const char* line) {
    if (!line) return LoadPedObject(line);

    int id = -1;
    char modelBuf[64] = {0};
    char txdBuf[64]   = {0};
    int consumed = 0;

    if (sscanf(line, " %d , %63[^, \t] , %63[^, \t] %n", &id, modelBuf, txdBuf, &consumed) >= 3) {
        std::string origModel  = ToLower(modelBuf);
        if (IsReservedPedSlot(id, origModel)) return LoadPedObject(line);
        std::string origTxd    = ToLower(txdBuf);
        std::string finalModel = g_EnableRegularPedRedirect ? ResolveRedirect(origModel) : origModel;

        if (IsBadModel(finalModel) && !IsSafeFallbackName(finalModel)) {
            WriteLogRaw("[BAD PED REDIRECT] peds.ide " + origModel + " (" + finalModel + ") -> " + g_DefaultFallback);
            finalModel = g_DefaultFallback;
        }

        std::string finalTxd = origTxd;
        bool replaced = (finalModel != origModel);
        if (replaced && origTxd == origModel) {
            finalTxd = finalModel;
        }

        g_PedIdToInfo[id] = { origModel, finalModel };
        g_PedNameToId[origModel] = id;

        if (replaced) {
            std::string newLine = std::to_string(id) + ", " + finalModel + ", " + finalTxd + (line + consumed);
            return LoadPedObject(newLine.c_str());
        }
    }
    return LoadPedObject(line);
}

// --- HOOK 3: Special & Cutscene Characters Redirect (Cutscene m_nKey Preserved!) ---
DECL_HOOKv(RequestSpecialModel, int slot, const char* name, int flags) {
    if (!name) {
        RequestSpecialModel(slot, name, flags);
        return;
    }

    bool isCutsceneSlot = (slot >= 300 && slot <= 319);
    std::string orig    = StripDff(name);
    bool allowRedirect  = isCutsceneSlot ? g_EnableCutsceneRedirect : g_EnableSpecialRedirect;
    std::string target  = allowRedirect ? ResolveRedirect(orig) : orig;

    if (IsBadModel(target) && !IsSafeFallbackName(target)) {
        std::string reason = g_BadReasons.count(target) ? g_BadReasons[target] : "UNSAFE";
        LogOnce("BAD_SP_" + target, std::string(isCutsceneSlot ? "[BAD MODEL FALLBACK] Cutscene " : "[BAD MODEL FALLBACK] Special ") +
                orig + " -> " + target + " (" + reason + ") -> Loaded: " + g_DefaultFallback);
        ShowHudMsg("Blocked: " + target + " -> " + g_DefaultFallback);
        target = g_DefaultFallback;
    } else if (target != orig && g_LogRedirects) {
        if (!isCutsceneSlot) {
            WriteLogRaw("[REDIRECT SPECIAL] " + orig + " -> " + target);
        }
    } else if (g_LogSpecialRequests) {
        WriteLogRaw(std::string(isCutsceneSlot ? "[LOAD CUTSCENE] " : "[LOAD SPECIAL] ") +
                    orig + " (slot " + std::to_string(slot) + ")");
    }

    if (isCutsceneSlot) {
        int csIdx = slot - 300;
        if (csIdx >= 0 && csIdx < 24) {
            g_CutsceneSlotToName[csIdx] = target;
        }
        g_LastCutsceneModel = target;
    } else {
        int normSlot = (slot >= 290 && slot <= 299) ? (slot - 289) : slot;
        if (normSlot >= 1 && normSlot <= 10) {
            g_SpecialSlotToName[normSlot] = target;
        }
        g_LastSpecialModel = target;
    }

    g_CurrSpecialOrig   = orig;
    g_CurrSpecialTarget = target;

    // CRITICAL FOR CUTSCENES (slots 300..319):
    // Pass ORIGINAL 'name' so CBaseModelInfo::m_nKey stays Hash(orig) for cutscene.ifp animation & bone attachment!
    // DirectoryFindItem (HOOK 4) will seamlessly serve the redirected AAxx.dff (or fallback) from custom.img!
    if (isCutsceneSlot) {
        RequestSpecialModel(slot, name, flags);
    } else {
        RequestSpecialModel(slot, target.c_str(), flags);
    }

    g_CurrSpecialOrig.clear();
    g_CurrSpecialTarget.clear();
}

// --- HOOK 4: Cutscene-Ready DirectoryFindItem (Redirect-First + Bad-Model Guard + Fallback) ---
DECL_HOOK(bool, DirectoryFindItem, void* self, const char* name, uint32_t& outOffset, uint32_t& outSize) {
    if (name && ms_pExtraObjectsDir && self == *ms_pExtraObjectsDir) {
        std::string lowName = ToLower(name);

        bool isNonDff = EndsWith(lowName, ".cut") || EndsWith(lowName, ".ifp") ||
                        EndsWith(lowName, ".txd") || EndsWith(lowName, ".dat");

        if (!isNonDff) {
            std::string cleanName = StripDff(lowName);
            std::string target    = g_EnableCutsceneRedirect ? ResolveRedirect(cleanName) : cleanName;

            if (IsBadModel(target) && !IsSafeFallbackName(target)) {
                std::string reason = g_BadReasons.count(target) ? g_BadReasons[target] : "UNSAFE";
                return ServeFallbackDff(
                    target,
                    "[BAD MODEL FALLBACK] " + cleanName + " -> " + target + " (" + reason + ")",
                    "Blocked",
                    outOffset, outSize
                );
            }

            if (g_CurrSpecialTarget.empty()) {
                g_LastCutsceneModel = target;
            }

            if (target != cleanName) {
                auto it = g_ImgDffMap.find(target);
                if (it != g_ImgDffMap.end()) {
                    outOffset = it->second.packedOffset;
                    outSize   = it->second.streamingSize;
                    if (g_LogRedirects) {
                        WriteLogRaw("[REDIRECT CUTSCENE] " + cleanName + " -> " + target);
                    }
                    return true;
                }
                std::string targetDff = target + ".dff";
                if (DirectoryFindItem(self, targetDff.c_str(), outOffset, outSize)) {
                    if (g_LogRedirects) {
                        WriteLogRaw("[REDIRECT CUTSCENE] " + cleanName + " -> " + target);
                    }
                    return true;
                }
            }

            auto itDirect = g_ImgDffMap.find(target);
            if (itDirect != g_ImgDffMap.end()) {
                outOffset = itDirect->second.packedOffset;
                outSize   = itDirect->second.streamingSize;
                return true;
            }

            if (DirectoryFindItem(self, name, outOffset, outSize)) {
                return true;
            }

            std::string logLine;
            if (!g_CurrSpecialOrig.empty() && g_CurrSpecialOrig != target) {
                logLine = "[MISSING SPECIAL] Requested: " + g_CurrSpecialOrig +
                          " -> Redirected: " + target + " (Not found/corrupt)";
            } else {
                logLine = "[MISSING SPECIAL] Requested: " + cleanName + " (Not found/corrupt)";
            }
            return ServeFallbackDff(cleanName, logLine, "Missing", outOffset, outSize);
        }
    }

    return DirectoryFindItem(self, name, outOffset, outSize);
}

// --- HOOK 5: Missing or Blacklisted Regular Ped Log + Safe Fallback ---
static void HookOf_RequestModel(int modelId, int flags) {
    // ID 0 = base CJ (player.img), IDs 290..299 = special01..special10, IDs 300..319 = cutscene slots
    // Special & cutscene models are handled by RequestSpecialModel + DirectoryFindItem!
    if (modelId <= 0 || (modelId >= 290 && modelId <= 319)) {
        RequestModel(modelId, flags);
        return;
    }
    if (!g_InLiveSwap && !g_ImgDffMap.empty()) {
        auto it = g_PedIdToInfo.find(modelId);
        if (it != g_PedIdToInfo.end()) {
            const PedInfo& info = it->second;
            if (IsReservedPedSlot(modelId, info.origName) || IsReservedPedSlot(modelId, info.finalName)) {
                RequestModel(modelId, flags);
                return;
            }

            bool isMissing = (g_ImgDffMap.find(info.finalName) == g_ImgDffMap.end());
            bool isBad     = IsBadModel(info.finalName) && !IsSafeFallbackName(info.finalName);

            if ((isMissing && g_EnableMissingFallback) || isBad) {
                std::string logLine = isBad ? "[BAD PED FALLBACK] " : "[MISSING PED] ";
                if (g_LogPedIdeID) {
                    logLine += "ID: " + std::to_string(modelId) + " | ";
                }
                if (info.origName != info.finalName) {
                    logLine += "Original: " + info.origName + " -> Redirected: " + info.finalName;
                } else {
                    logLine += "Name: " + info.origName;
                }
                if (isBad) {
                    std::string reason = g_BadReasons.count(info.finalName) ? g_BadReasons[info.finalName] : "UNSAFE";
                    logLine += " (" + reason + ")";
                } else {
                    logLine += " (Not found/corrupt in any IMG)";
                }

                int fallbackId = GetFallbackPedModelId();
                if (fallbackId >= 0) {
                    logLine += " -> Fallback ID: " + std::to_string(fallbackId) + " (" + g_DefaultFallback + ")";
                }

                LogOnce("PED_" + std::to_string(modelId), logLine);
                ShowHudMsg(std::string(isBad ? "Blocked: " : "Missing: ") + info.finalName + " -> " + g_DefaultFallback);

                if (fallbackId >= 0 && fallbackId != modelId) {
                    RequestModel(fallbackId, flags);
                    return;
                }
            }
        }
    }
    RequestModel(modelId, flags);
}

// --- HOOK 6: CPed::Render (Protected with SIGSEGV Crash-Catcher) ---
DECL_HOOKv(PedRender, void* ped) {
    std::string prevModel = g_CurrRenderModel;
    uint16_t    prevId    = g_CurrRenderModelId;
    bool        prevIsCJ  = g_CurrRenderIsCJ;

    uint16_t    pedId    = GetEntityModelId(ped);
    bool        isCJ     = IsEntityBaseCJ(ped, pedId);
    std::string pedModel = isCJ ? "player" : GetModelNameFromEntity(ped, false);

    if ((g_EnableVBufGuard || g_EnableCrashCatcher) && !isCJ && !pedModel.empty() &&
        IsBadModel(pedModel) && !IsSafeFallbackName(pedModel)) {
        return;
    }

    g_CurrRenderModel   = pedModel;
    g_CurrRenderModelId = pedId;
    g_CurrRenderIsCJ    = isCJ;
    g_LastVBufAttempt   = 0;
    g_InPedRender++;

    bool ok = GuardedCallVoid1(PedRender, ped);

    g_InPedRender--;
    if (!ok) {
        HandleCaughtModelCrash("PED_RENDER", true, g_LastVBufAttempt);
    }

    g_CurrRenderModel   = prevModel;
    g_CurrRenderModelId = prevId;
    g_CurrRenderIsCJ    = prevIsCJ;
}

// --- HOOK 7: CEntity::Render (Covers Cutscenes 300..319 & Alpha/Fading Peds 1..299!) ---
DECL_HOOKv(EntityRender, void* entity) {
    uint16_t entId = GetEntityModelId(entity);
    if (entId < 1 || entId > 319 || g_InPedRender > 0) {
        EntityRender(entity);
        return;
    }

    bool isCutscene = (entId >= 300 && entId <= 319);
    std::string prevModel = g_CurrRenderModel;
    uint16_t    prevId    = g_CurrRenderModelId;
    bool        prevIsCJ  = g_CurrRenderIsCJ;
    std::string entModel  = GetModelNameFromEntity(entity, isCutscene);

    if ((g_EnableVBufGuard || g_EnableCrashCatcher) && !entModel.empty() &&
        IsBadModel(entModel) && !IsSafeFallbackName(entModel)) {
        return;
    }

    g_CurrRenderModel   = entModel;
    g_CurrRenderModelId = entId;
    g_CurrRenderIsCJ    = false;
    g_LastVBufAttempt   = 0;
    if (isCutscene) g_InCutsceneRender++;
    else            g_InPedRender++;

    bool ok = GuardedCallVoid1(EntityRender, entity);

    if (isCutscene) g_InCutsceneRender--;
    else            g_InPedRender--;

    if (!ok) {
        HandleCaughtModelCrash(isCutscene ? "CUTSCENE_RENDER" : "ENTITY_PED_RENDER", true, g_LastVBufAttempt);
    }

    g_CurrRenderModel   = prevModel;
    g_CurrRenderModelId = prevId;
    g_CurrRenderIsCJ    = prevIsCJ;
}

// --- HOOK 8: CVisibilityPlugins::InsertEntityIntoSortedList ---
DECL_HOOK(bool, InsertEntityIntoSortedList, void* entity, float distance) {
    uint16_t entId = GetEntityModelId(entity);
    if (entId < 1 || entId > 319) {
        bool res = false;
        if (!GuardedCallVisSort(InsertEntityIntoSortedList, entity, distance, &res)) {
            LogOnce("VIS_WORLD_" + std::to_string(entId),
                "[CRASH SAVED] Alpha sort crash on world entity ID: " + std::to_string(entId));
            return false;
        }
        return res;
    }

    bool isCutscene = (entId >= 300 && entId <= 319);
    std::string entModel = GetModelNameFromEntity(entity, isCutscene);
    if ((g_EnableVBufGuard || g_EnableCrashCatcher) && !entModel.empty() &&
        IsBadModel(entModel) && !IsSafeFallbackName(entModel)) {
        return false;
    }

    std::string prevModel = g_CurrRenderModel;
    uint16_t    prevId    = g_CurrRenderModelId;
    bool        prevIsCJ  = g_CurrRenderIsCJ;
    g_CurrRenderModel     = entModel;
    g_CurrRenderModelId   = entId;
    g_CurrRenderIsCJ      = false;

    bool res = false;
    bool ok  = GuardedCallVisSort(InsertEntityIntoSortedList, entity, distance, &res);

    if (!ok) {
        HandleCaughtModelCrash("VIS_SORT", true, g_LastVBufAttempt);
        res = false;
    }

    g_CurrRenderModel   = prevModel;
    g_CurrRenderModelId = prevId;
    g_CurrRenderIsCJ    = prevIsCJ;
    return res;
}

// --- HOOK 9: CVisibilityPlugins::RenderPedCB (Guards alpha-pass peds under VBufGuard + CrashCatcher) ---
DECL_HOOK(void*, RenderPedCB, void* atomic) {
    g_InPedRender++;
    void* ret = nullptr;
    if (!g_EnableCrashCatcher) {
        ret = RenderPedCB(atomic);
    } else if (!GuardedCallPtr1(RenderPedCB, atomic, &ret)) {
        g_InPedRender--;
        HandleCaughtModelCrash("RENDER_PED_CB", true, g_LastVBufAttempt);
        return nullptr;
    }
    g_InPedRender--;
    return ret;
}

// --- HOOK 10: _rxOpenGLInstance (Strictly scoped to Peds & Cutscenes) ---
DECL_HOOK(void*, RxOpenGLInstance, void* object, void* instanceObject, void** repEntry,
          void* meshHeader, int instanceD3D9, void* callback) {
    bool isGuardedEntity = (g_InPedRender > 0 || g_InCutsceneRender > 0);
    if (!isGuardedEntity) {
        return RxOpenGLInstance(object, instanceObject, repEntry, meshHeader, instanceD3D9, callback);
    }

    g_InOpenGLInstance++;
    bool     prevHit   = g_VBufOverflowHit;
    uint32_t prevBytes = g_VBufOverflowBytes;
    g_VBufOverflowHit   = false;
    g_VBufOverflowBytes = 0;

    void* ret = nullptr;
    bool ok = true;

    if (g_EnableCrashCatcher) {
        ok = GuardedCallOglInst(RxOpenGLInstance, object, instanceObject, repEntry, meshHeader, instanceD3D9, callback, &ret);
    } else {
        ret = RxOpenGLInstance(object, instanceObject, repEntry, meshHeader, instanceD3D9, callback);
    }

    bool     hitNow   = g_VBufOverflowHit;
    uint32_t hitBytes = g_VBufOverflowBytes;
    g_VBufOverflowHit   = prevHit;
    g_VBufOverflowBytes = prevBytes;
    g_InOpenGLInstance--;

    if (!ok) {
        if (repEntry) *repEntry = nullptr;
        HandleCaughtModelCrash("OPENGL_INSTANCE", true, g_LastVBufAttempt);
        return nullptr;
    }

    if (hitNow) {
        if (repEntry) *repEntry = nullptr;
        HandleCaughtModelCrash("VBUF_LIMIT", false, hitBytes);
        return nullptr;
    }

    return ret;
}

// --- HOOK 11: RQVertexBuffer::Update (Ped/Cutscene ONLY + Protects HD CJ player.img!) ---
DECL_HOOKv(RQVertexBufferUpdate, void* self, const void* data, unsigned int size) {
    if (g_InPedRender > 0 || g_InCutsceneRender > 0) {
        g_LastVBufAttempt = (uint32_t)size;
        uint32_t kb = (uint32_t)size / 1024u;
        bool isBaseCJ = g_CurrRenderIsCJ;

        if (g_LogVBufAboveKB > 0 && kb >= g_LogVBufAboveKB) {
            std::string mname = !g_CurrRenderModel.empty() ? g_CurrRenderModel : "unknown";
            LogOnce("VBUF_INFO_" + mname + "_" + std::to_string(kb),
                "[VBUF INFO] Model: '" + mname + "' (ID: " + std::to_string(g_CurrRenderModelId) +
                ") | VBuf: " + std::to_string(kb) + " KB | Limit: " + std::to_string(g_MaxVBufKB) +
                " KB" + (isBaseCJ ? " [CJ-SKIP]" : ""));
        }

        if (g_EnableVBufGuard && !(g_SkipPlayerCJGuard && isBaseCJ)) {
            uint32_t maxBytes = g_MaxVBufKB * 1024u;
            if (size > maxBytes) {
                g_VBufOverflowHit   = true;
                g_VBufOverflowBytes = (uint32_t)size;
                return;
            }
        }
    }
    RQVertexBufferUpdate(self, data, size);
}

// --- HOOK 12 & 13: Live Model Swap for NPC Peds & Player ---
DECL_HOOKv(PedProcessControl, void* ped) {
    TryLiveSwapBadPed(ped);
    PedProcessControl(ped);
}

DECL_HOOKv(PlayerProcessControl, void* playerPed) {
    TryLiveSwapBadPed(playerPed);
    PlayerProcessControl(playerPed);
}

// --- AML Lifecycle ---
extern "C" void OnAllModsLoaded() {
    EnsureSignalHandlerInstalled(true);
}

extern "C" void OnModLoad() {
    g_ConfigDir = aml->GetConfigPath();
    while (!g_ConfigDir.empty() && (g_ConfigDir.back() == '/' || g_ConfigDir.back() == '\\')) {
        g_ConfigDir.pop_back();
    }

    LoadIniSettings();

    g_ExtraDir    = g_ConfigDir + "/" + g_SubFolderName;
    EnsureDirExists(g_ExtraDir);
    g_LogFilePath = g_ExtraDir + "/missing_models.log";

    LoadRedirectList();
    LoadBadModelsList();

    if (g_EnableLogging) {
        FILE* f = fopen(g_LogFilePath.c_str(), "w");
        if (f) {
            fprintf(f, "=== PedRedirect v2.6 (Cutscene-Key Fix + Per-Slot Tracking + Safe VBuf Guard) Log ===\n");
            fprintf(f, "RedirectFile: %s | Rules: %zu | Default: %s | Blacklisted: %zu\n",
                g_RedirectPath.c_str(), g_RedirectMap.size(), g_DefaultFallback.c_str(), g_BadModels.size());
            fprintf(f, "VBufGuard: %d (%u KB, SafeCap:%d, SkipCJ:%d) | CrashCatch: %d | LiveSwap: %d | DffVal: %d | HudMsg: %d\n",
                g_EnableVBufGuard ? 1 : 0, g_MaxVBufKB, g_SafeVBufCap ? 1 : 0, g_SkipPlayerCJGuard ? 1 : 0,
                g_EnableCrashCatcher ? 1 : 0, g_EnableLiveSwap ? 1 : 0,
                g_EnableDffValidate ? 1 : 0, g_EnableHudMessages ? 1 : 0);
            fflush(f);
            fclose(f);
        }
    }

    void* hGTASA = aml->GetLibHandle("libGTASA.so");
    if (!hGTASA) {
        WriteLogRaw("[ERROR] libGTASA.so handle not found!");
        return;
    }

    SET_TO(ms_pExtraObjectsDir, aml->GetSym(hGTASA, "_ZN10CStreaming19ms_pExtraObjectsDirE"));
    SET_TO(StorageRootBuffer,   aml->GetSym(hGTASA, "StorageRootBuffer"));
    SET_TO(CStreaming_LoadAllRequestedModels, aml->GetSym(hGTASA, "_ZN10CStreaming22LoadAllRequestedModelsEb"));
    SET_TO(CEntity_DeleteRwObject, aml->GetSym(hGTASA, "_ZN7CEntity14DeleteRwObjectEv"));
    SET_TO(FindPlayerPed_Fn,    aml->GetSym(hGTASA, "_Z13FindPlayerPedi"));

    uintptr_t symHud = aml->GetSym(hGTASA, "_ZN4CHud14SetHelpMessageEPKcPtbbbj");
    if (!symHud) symHud = aml->GetSym(hGTASA, "_ZN4CHud14SetHelpMessageEPKcPtbbb");
    SET_TO(Hud_SetHelpMessage, symHud);

    // Preload data/peds.ide directly so MINFO.BIN cache never leaves ped IDs empty!
    PreloadPedsIdeFallback();

    uintptr_t symLoadCd    = aml->GetSym(hGTASA, "_ZN10CStreaming15LoadCdDirectoryEPKci");
    uintptr_t symLoadPed   = aml->GetSym(hGTASA, "_ZN11CFileLoader13LoadPedObjectEPKc");
    uintptr_t symReqSpec   = aml->GetSym(hGTASA, "_ZN10CStreaming19RequestSpecialModelEiPKci");
    uintptr_t symReqModel  = aml->GetSym(hGTASA, "_ZN10CStreaming12RequestModelEii");
    uintptr_t symSetMdl    = aml->GetSym(hGTASA, "_ZN4CPed13SetModelIndexEj");
    if (!symSetMdl) symSetMdl = aml->GetSym(hGTASA, "_ZN7CEntity13SetModelIndexEj");

    uintptr_t symFindItem  = aml->GetSym(hGTASA, "_ZNK10CDirectory8FindItemEPKcRjS2_");
    if (!symFindItem) symFindItem = aml->GetSym(hGTASA, "_ZN10CDirectory8FindItemEPKcRjS2_");

    uintptr_t symPedRender = aml->GetSym(hGTASA, "_ZN4CPed6RenderEv");
    uintptr_t symEntRender = aml->GetSym(hGTASA, "_ZN7CEntity6RenderEv");
    uintptr_t symVisSort   = aml->GetSym(hGTASA, "_ZN18CVisibilityPlugins26InsertEntityIntoSortedListEP7CEntityf");
    uintptr_t symPedCB     = aml->GetSym(hGTASA, "_ZN18CVisibilityPlugins11RenderPedCBEP8RpAtomic");
    uintptr_t symOglInst   = aml->GetSym(hGTASA, "_Z17_rxOpenGLInstancePvS_PP10RwResEntryP12RpMeshHeaderiPFiS_P24RxOpenGLMeshInstanceDataiiE");
    uintptr_t symVBufUpd   = aml->GetSym(hGTASA, "_ZN14RQVertexBuffer6UpdateEPKvj");
    uintptr_t symPedProc   = aml->GetSym(hGTASA, "_ZN4CPed14ProcessControlEv");
    uintptr_t symPlyProc   = aml->GetSym(hGTASA, "_ZN10CPlayerPed14ProcessControlEv");

    if (symLoadCd)   HOOK(LoadCdDirectory,     symLoadCd);
    if (symLoadPed)  HOOK(LoadPedObject,       symLoadPed);
    if (symReqSpec)  HOOK(RequestSpecialModel, symReqSpec);
    if (symFindItem) HOOK(DirectoryFindItem,   symFindItem);
    if (symReqModel) HOOK(RequestModel,        symReqModel);
    if (symSetMdl)   HOOK(PedSetModelIndex,    symSetMdl);

    if (g_EnableVBufGuard || g_EnableCrashCatcher) {
        if (symPedRender) HOOK(PedRender,                  symPedRender);
        if (symEntRender) HOOK(EntityRender,               symEntRender);
        if (symVisSort)   HOOK(InsertEntityIntoSortedList, symVisSort);
        if (symPedCB)     HOOK(RenderPedCB,                symPedCB);
        if (symOglInst)   HOOK(RxOpenGLInstance,           symOglInst);
        if (symVBufUpd)   HOOK(RQVertexBufferUpdate,       symVBufUpd);
    }

    if (g_EnableLiveSwap) {
        if (symPedProc) HOOK(PedProcessControl,    symPedProc);
        if (symPlyProc) HOOK(PlayerProcessControl, symPlyProc);
    }

    char status[440];
    snprintf(status, sizeof(status),
        "[HOOKS] LoadCd:%d LoadPed:%d ReqSpec:%d FindItem:%d ReqModel:%d SetMdl:%d PedRnd:%d EntRnd:%d VisSort:%d PedCB:%d OglInst:%d VBufUpd:%d PedProc:%d PlyProc:%d DelRw:%d LoadAll:%d FindPly:%d",
        symLoadCd != 0, symLoadPed != 0, symReqSpec != 0,
        symFindItem != 0, symReqModel != 0, symSetMdl != 0,
        symPedRender != 0, symEntRender != 0, symVisSort != 0, symPedCB != 0,
        symOglInst != 0, symVBufUpd != 0,
        symPedProc != 0, symPlyProc != 0,
        CEntity_DeleteRwObject != nullptr, CStreaming_LoadAllRequestedModels != nullptr,
        FindPlayerPed_Fn != nullptr);
    WriteLogRaw(status);
}
