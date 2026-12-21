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

MYMOD(net.aryan.pedredirect, PedRedirect, 2.9.2, Aryan)
NEEDGAME(com.rockstargames.gtasa)

static bool        g_EnableRedirect           = true;
static bool        g_EnableRegularPedRedirect = true;
static bool        g_EnableSpecialRedirect    = true;
static bool        g_EnableCutsceneRedirect   = true;
static bool        g_EnableMissingFallback    = true;
static std::string g_SubFolderName            = "ARYANY";

static bool        g_EnableCrashCatcher       = true;
static bool        g_EnableVBufGuard          = true;
static uint32_t    g_MaxVBufKB                = 1016;
static bool        g_SafeVBufCap              = true;
static bool        g_SkipPlayerCJGuard        = true;
static bool        g_EnableDffValidate        = true;
static bool        g_EnableNonPedGuard        = true;
static bool        g_EnableAutoBlacklist      = true;
static bool        g_EnableLiveSwap           = true;

static bool        g_EnableLogging            = true;
static bool        g_LogPedIdeID              = true;
static bool        g_LogRedirects             = true;
static bool        g_LogSpecialRequests       = true;
static uint32_t    g_LogVBufAboveKB           = 950;
static bool        g_EnableHudMessages        = true;

static std::string g_ConfigDir, g_ExtraDir, g_LogFilePath, g_BadListPath, g_RedirectPath;
static std::string g_DefaultFallback = "wfybe";
static std::vector<std::string> g_BaseDirs;

struct ImgEntry { uint32_t packedOffset; uint16_t streamingSize; bool isCustom; bool hasPedSkin; };
struct PedInfo  { std::string origName; std::string finalName; };

static std::unordered_map<std::string, std::string> g_RedirectMap;
static std::unordered_map<std::string, ImgEntry>    g_ImgDffMap;
static std::unordered_map<int, PedInfo>             g_PedIdToInfo;
static std::unordered_map<std::string, int>         g_PedNameToId;
static std::unordered_set<std::string>              g_LoggedKeys;
static std::unordered_set<std::string>              g_BadModels;
static std::unordered_map<std::string, std::string> g_BadReasons;

static int g_ModelIndexOffset = -1, g_ModelOffCandidate = -1, g_ModelOffConfirmCnt = 0;
static std::string g_SpecialSlotToName[12], g_CutsceneSlotToName[24];
static std::string g_CurrSpecialOrig, g_CurrSpecialTarget, g_LastSpecialModel, g_LastCutsceneModel, g_CurrRenderModel;
static bool        g_CurrSpecialIsCutscene = false, g_CurrRenderIsCJ = false, g_InLiveSwap = false, g_VBufOverflowHit = false;
static uint16_t    g_CurrRenderModelId = 0xFFFFu;
static int         g_InPedRender = 0, g_InCutsceneRender = 0;
static uint32_t    g_VBufOverflowBytes = 0, g_LastVBufAttempt = 0;

static constexpr int MAX_JUMP_DEPTH = 12;
static sigjmp_buf            g_JumpStack[MAX_JUMP_DEPTH];
static volatile sig_atomic_t g_JumpDepth = 0, g_CaughtSignal = 0;
static volatile pid_t        g_GuardTid = 0;
static void* volatile        g_CaughtFaultAddr = nullptr;
static bool                  g_SigInstalled = false;
static struct sigaction      g_PrevSigSegv = {}, g_PrevSigBus = {};

static void** ms_pExtraObjectsDir = nullptr;
static char*  StorageRootBuffer   = nullptr;
static void  (*Hud_SetHelpMessage)(const char*, uint16_t*, bool, bool, bool, uint32_t) = nullptr;
static void  (*CEntity_DeleteRwObject)(void*) = nullptr;
static void* (*FindPlayerPed_Fn)(int)         = nullptr;
static void  (*RequestModel)(int, int)        = nullptr;
static void  (*PedSetModelIndex)(void*, unsigned) = nullptr;
static void WriteLogRaw(const std::string& line);

static inline pid_t GetCurrentTid() { return (pid_t)syscall(SYS_gettid); }

static void PedCrashSignalHandler(int sig, siginfo_t* info, void* uctx) {
    if (g_EnableCrashCatcher && g_JumpDepth > 0 && GetCurrentTid() == g_GuardTid) {
        g_CaughtSignal = sig;
        g_CaughtFaultAddr = info ? info->si_addr : nullptr;
        int idx = (int)g_JumpDepth - 1;
        if (idx >= 0 && idx < MAX_JUMP_DEPTH) siglongjmp(g_JumpStack[idx], 1);
    }
    struct sigaction* prev = (sig == SIGBUS) ? &g_PrevSigBus : &g_PrevSigSegv;
    if ((prev->sa_flags & SA_SIGINFO) && prev->sa_sigaction && prev->sa_sigaction != PedCrashSignalHandler) prev->sa_sigaction(sig, info, uctx);
    else if (prev->sa_handler && prev->sa_handler != SIG_DFL && prev->sa_handler != SIG_IGN) prev->sa_handler(sig);
    else { signal(sig, SIG_DFL); raise(sig); }
}

static void InstallSignalHandlerOnce() {
    if (!g_EnableCrashCatcher || g_SigInstalled) return;
    struct sigaction sa, oldSegv, oldBus;
    memset(&sa, 0, sizeof(sa)); memset(&oldSegv, 0, sizeof(oldSegv)); memset(&oldBus, 0, sizeof(oldBus));
    sa.sa_sigaction = PedCrashSignalHandler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = SA_SIGINFO | SA_NODEFER;
    if (sigaction(SIGSEGV, &sa, &oldSegv) == 0 && oldSegv.sa_sigaction != PedCrashSignalHandler) g_PrevSigSegv = oldSegv;
    if (sigaction(SIGBUS,  &sa, &oldBus)  == 0 && oldBus.sa_sigaction  != PedCrashSignalHandler) g_PrevSigBus  = oldBus;
    g_SigInstalled = true;
    WriteLogRaw("[SIGGUARD] SIGSEGV/SIGBUS crash-catcher armed (v2.9.2)");
}

static std::string ToLower(std::string s) { for (char& c : s) c = (char)std::tolower((unsigned char)c); return s; }
static bool EndsWith(const std::string& s, const char* suf) { size_t n = strlen(suf); return s.size() >= n && s.compare(s.size() - n, n, suf) == 0; }
static std::string StripDff(std::string s) { std::string o; for (unsigned char c : s) { if (c < 32 || c > 126) break; if (std::isalnum(c) || c == '_' || c == '-' || c == '.') o.push_back((char)std::tolower(c)); else break; if (o.size() >= 23) break; } return (o.size() > 4 && o.compare(o.size() - 4, 4, ".dff") == 0) ? o.substr(0, o.size() - 4) : o; }
static std::string Trim(const std::string& s) {
    size_t a = 0, b = s.size();
    while (a < b && std::isspace((unsigned char)s[a])) a++;
    while (b > a && std::isspace((unsigned char)s[b - 1])) b--;
    return s.substr(a, b - a);
}
static bool FileExists(const std::string& p) { FILE* f = fopen(p.c_str(), "rb"); if (f) { fclose(f); return true; } return false; }
static void EnsureDirExists(const std::string& p) { if (!p.empty()) mkdir(p.c_str(), 0777); }
static std::string SanitizeFolderName(const std::string& raw) {
    std::string out;
    for (char c : raw) if (std::isalnum((unsigned char)c) || c == '_' || c == '-') out.push_back(c);
    return out.empty() ? "ARYANY" : out;
}
static bool IsReservedPedSlot(int id, const std::string& n) {
    return id <= 0 || (id >= 290 && id <= 319) || n == "null" || n == "player" || (n.size() >= 7 && n.compare(0, 7, "special") == 0);
}
static bool IsSafeFallbackName(const std::string& n) { return n.empty() || n == g_DefaultFallback || n == "male01" || n == "player"; }
static bool IsValidPedModelId(unsigned int id) {
    if (id == 0u || (id >= 290u && id <= 319u)) return true;
    return g_PedIdToInfo.empty() ? (id <= 289u) : (g_PedIdToInfo.find((int)id) != g_PedIdToInfo.end());
}
static void WriteLogRaw(const std::string& line) {
    if (!g_EnableLogging || g_LogFilePath.empty()) return;
    FILE* f = fopen(g_LogFilePath.c_str(), "a");
    if (f) { fprintf(f, "%s\n", line.c_str()); fflush(f); fclose(f); }
}
static void LogOnce(const std::string& k, const std::string& line) {
    if (!g_EnableLogging || g_LoggedKeys.count(k)) return;
    g_LoggedKeys.insert(k); WriteLogRaw(line);
}
static void ShowHudMsg(const std::string& msg) {
    if (!g_EnableHudMessages || !Hud_SetHelpMessage) return;
    uint16_t u16[256]; size_t n = msg.size() < 255 ? msg.size() : 255;
    for (size_t i = 0; i < n; ++i) u16[i] = (uint8_t)msg[i];
    u16[n] = 0; Hud_SetHelpMessage("PR_MSG", u16, true, false, false, 0);
}
static bool IsBadModel(const std::string& n) { return !n.empty() && g_BadModels.count(n) > 0; }
static void AddBadModel(const std::string& raw, const std::string& reason, bool persist) {
    std::string n = StripDff(raw);
    if (IsSafeFallbackName(n)) return;
    bool isNew = !g_BadModels.count(n);
    g_BadModels.insert(n);
    if (!reason.empty()) g_BadReasons[n] = reason;
    if (isNew && persist && g_EnableAutoBlacklist && !g_BadListPath.empty()) {
        EnsureDirExists(g_ExtraDir);
        FILE* f = fopen(g_BadListPath.c_str(), "a");
        if (f) { fprintf(f, "%s # %s\n", n.c_str(), reason.c_str()); fflush(f); fclose(f); }
    }
}
static std::string ResolveRedirect(const std::string& n) {
    std::string cur = n;
    if (g_EnableRedirect) for (int h = 0; h < 5; ++h) { auto it = g_RedirectMap.find(cur); if (it == g_RedirectMap.end() || it->second == cur) break; cur = it->second; }
    return cur;
}
static int GetFallbackPedModelId() {
    auto it = g_PedNameToId.find(g_DefaultFallback); if (it != g_PedNameToId.end()) return it->second;
    auto em = g_PedNameToId.find("male01"); if (em != g_PedNameToId.end()) return em->second;
    return 7;
}
static bool ValidateDffAndCheckSkin(FILE* fp, uint32_t offSec, uint16_t szSec, bool checkSkin, bool& outHasSkin, std::string& outReason) {
    outHasSkin = true;
    if (!fp || szSec == 0) { outReason = "EMPTY_ENTRY"; return false; }
    uint64_t baseOff = (uint64_t)offSec * 2048ULL, endOff = baseOff + (uint64_t)szSec * 2048ULL;
    if (endOff > 0x7FFFFFFFULL || fseek(fp, (long)baseOff, SEEK_SET) != 0) return true;
    uint32_t h[3] = {0, 0, 0};
    if (fread(h, 4, 3, fp) != 3) { outReason = "CORRUPT_EOF"; return false; }
    if (h[0] != 0x10u) { outReason = "CORRUPT_HEADER"; return false; }
    if (!checkSkin) return true;
    outHasSkin = false;
    uint64_t clumpEnd = baseOff + 12ULL + (uint64_t)h[1];
    if (clumpEnd > endOff) clumpEnd = endOff;
    uint64_t pos = baseOff + 12ULL;
    while (pos + 12ULL <= clumpEnd) {
        if (fseek(fp, (long)pos, SEEK_SET) != 0) break;
        uint32_t ch[3] = {0, 0, 0};
        if (fread(ch, 4, 3, fp) != 3) break;
        uint64_t cnext = pos + 12ULL + (uint64_t)ch[1];
        if (ch[0] == 0x1Au) {
            uint64_t gp = pos + 12ULL, gend = (cnext <= clumpEnd ? cnext : clumpEnd);
            while (gp + 12ULL <= gend) {
                if (fseek(fp, (long)gp, SEEK_SET) != 0) break;
                uint32_t gh[3] = {0, 0, 0};
                if (fread(gh, 4, 3, fp) != 3) break;
                uint64_t gnext = gp + 12ULL + (uint64_t)gh[1];
                if (gh[0] == 0x0Fu) {
                    uint64_t ep = gp + 12ULL, eend = (gnext <= gend ? gnext : gend);
                    while (ep + 12ULL <= eend) {
                        if (fseek(fp, (long)ep, SEEK_SET) != 0) break;
                        uint32_t eh[3] = {0, 0, 0};
                        if (fread(eh, 4, 3, fp) != 3) break;
                        uint64_t enext = ep + 12ULL + (uint64_t)eh[1];
                        if (eh[0] == 0x03u) {
                            uint64_t xp = ep + 12ULL, xend = (enext <= eend ? enext : eend);
                            while (xp + 12ULL <= xend) {
                                if (fseek(fp, (long)xp, SEEK_SET) != 0) break;
                                uint32_t xh[3] = {0, 0, 0};
                                if (fread(xh, 4, 3, fp) != 3) break;
                                uint64_t xnext = xp + 12ULL + (uint64_t)xh[1];
                                if (xh[0] == 0x0116u) { outHasSkin = true; return true; }
                                if (xnext <= xp || xnext > xend) break;
                                xp = xnext;
                            }
                        }
                        if (enext <= ep || enext > eend) break;
                        ep = enext;
                    }
                }
                if (gnext <= gp || gnext > gend) break;
                gp = gnext;
            }
        }
        if (cnext <= pos || cnext > clumpEnd) break;
        pos = cnext;
    }
    return true;
}
static FILE* OpenCaseInsensitive(const std::string& baseDir, const std::string& rel) {
    FILE* fp = fopen((baseDir + "/" + rel).c_str(), "rb"); if (fp) return fp;
    fp = fopen((baseDir + "/" + ToLower(rel)).c_str(), "rb"); if (fp) return fp;
    std::string curr = baseDir; size_t pos = 0;
    while (pos < rel.size()) {
        size_t sl = rel.find('/', pos);
        std::string part = (sl == std::string::npos) ? rel.substr(pos) : rel.substr(pos, sl - pos);
        pos = (sl == std::string::npos) ? rel.size() : sl + 1;
        if (part.empty()) continue;
        DIR* d = opendir(curr.c_str()); if (!d) return nullptr;
        std::string m; struct dirent* e;
        while ((e = readdir(d)) != nullptr) if (strcasecmp(e->d_name, part.c_str()) == 0) { m = e->d_name; break; }
        closedir(d); if (m.empty()) return nullptr;
        curr += "/" + m;
    }
    return fopen(curr.c_str(), "rb");
}

static void BuildBaseDirs() {
    g_BaseDirs.clear();
    g_BaseDirs.push_back("/storage/emulated/0/Android_unprotected/data/com.rockstargames.gtasa/files");
    std::string cfg = g_ConfigDir; while (!cfg.empty() && (cfg.back() == '/' || cfg.back() == '\\')) cfg.pop_back();
    size_t sl = cfg.find_last_of('/'); if (sl != std::string::npos) g_BaseDirs.push_back(cfg.substr(0, sl) + "/files");
    if (StorageRootBuffer && StorageRootBuffer[0]) g_BaseDirs.push_back(StorageRootBuffer);
    const char* dp = aml->GetDataPath(); if (dp && dp[0]) g_BaseDirs.push_back(dp);
    g_BaseDirs.push_back("/storage/emulated/0/Android/data/com.rockstargames.gtasa/files");
}

static void PreloadPedsIdeFallback() {
    if (g_BaseDirs.empty()) BuildBaseDirs();
    FILE* fp = nullptr; for (const auto& b : g_BaseDirs) if ((fp = OpenCaseInsensitive(b, "data/peds.ide"))) break;
    if (!fp) return;
    bool inPeds = false; int loaded = 0; char buf[512];
    while (fgets(buf, sizeof(buf), fp)) {
        std::string l = Trim(buf); if (l.empty() || l[0] == '#') continue;
        std::string low = ToLower(l);
        if (low == "peds") { inPeds = true; continue; }
        if (low == "end")  { inPeds = false; continue; }
        if (!inPeds) continue;
        int id = -1; char m[64] = {0}, t[64] = {0};
        if (sscanf(l.c_str(), " %d , %63[^, \t] , %63[^, \t]", &id, m, t) >= 3) {
            std::string om = ToLower(m); if (IsReservedPedSlot(id, om)) continue;
            std::string fm = g_EnableRegularPedRedirect ? ResolveRedirect(om) : om;
            if (IsBadModel(fm) && !IsSafeFallbackName(fm)) fm = g_DefaultFallback;
            if (!g_PedIdToInfo.count(id)) g_PedIdToInfo[id] = { om, fm };
            if (!g_PedNameToId.count(om)) g_PedNameToId[om] = id;
            loaded++;
        }
    }
    fclose(fp);
    WriteLogRaw("[PEDS.IDE] Preloaded " + std::to_string(loaded) + " peds (Fallback '" + g_DefaultFallback + "' -> ID " + std::to_string(GetFallbackPedModelId()) + ")");
}

static void WriteFullIni(const std::string& p) {
    FILE* f = fopen(p.c_str(), "w"); if (!f) return;
    fprintf(f, "# PedRedirect v2.9.2\n[General]\nEnableRedirect = %d\nEnableRegularPedRedirect = %d\nEnableSpecialRedirect = %d\nEnableCutsceneRedirect = %d\nEnableMissingFallback = %d\nSubFolder = %s\n\n[CrashGuard]\nEnableCrashCatcher = %d\nEnableVBufGuard = %d\nMaxVBufKB = %u\nSafeVBufCap = %d\nSkipPlayerCJGuard = %d\nEnableDffValidate = %d\nEnableNonPedGuard = %d\nEnableAutoBlacklist = %d\nEnableLiveSwap = %d\n\n[Logging]\nEnableLogging = %d\nLogPedIdeID = %d\nLogRedirects = %d\nLogSpecialRequests = %d\nLogVBufAboveKB = %u\nEnableHudMessages = %d\n",
        g_EnableRedirect, g_EnableRegularPedRedirect, g_EnableSpecialRedirect, g_EnableCutsceneRedirect, g_EnableMissingFallback, g_SubFolderName.c_str(),
        g_EnableCrashCatcher, g_EnableVBufGuard, g_MaxVBufKB, g_SafeVBufCap, g_SkipPlayerCJGuard, g_EnableDffValidate, g_EnableNonPedGuard, g_EnableAutoBlacklist, g_EnableLiveSwap,
        g_EnableLogging, g_LogPedIdeID, g_LogRedirects, g_LogSpecialRequests, g_LogVBufAboveKB, g_EnableHudMessages);
    fclose(f);
}

static void LoadIniSettings() {
    std::string p = g_ConfigDir + "/PedRedirect.ini";
    FILE* f = fopen(p.c_str(), "r"); if (!f) { WriteFullIni(p); return; }
    bool hasNP = false; char buf[256];
    while (fgets(buf, sizeof(buf), f)) {
        std::string l = Trim(buf); if (l.empty() || l[0] == ';' || l[0] == '#' || l[0] == '[') continue;
        size_t eq = l.find('='); if (eq == std::string::npos) continue;
        std::string k = ToLower(Trim(l.substr(0, eq))), v = Trim(l.substr(eq + 1)); int n = atoi(v.c_str());
        if (k == "enableredirect") g_EnableRedirect = (n != 0);
        else if (k == "enableregularpedredirect") g_EnableRegularPedRedirect = (n != 0);
        else if (k == "enablespecialredirect") g_EnableSpecialRedirect = (n != 0);
        else if (k == "enablecutsceneredirect") g_EnableCutsceneRedirect = (n != 0);
        else if (k == "enablemissingfallback") g_EnableMissingFallback = (n != 0);
        else if (k == "subfolder") g_SubFolderName = SanitizeFolderName(v);
        else if (k == "enablecrashcatcher") g_EnableCrashCatcher = (n != 0);
        else if (k == "enablevbufguard") g_EnableVBufGuard = (n != 0);
        else if (k == "maxvbufkb" && n >= 512 && n <= 4096) g_MaxVBufKB = (uint32_t)n;
        else if (k == "safevbufcap") g_SafeVBufCap = (n != 0);
        else if (k == "skipplayercjguard") g_SkipPlayerCJGuard = (n != 0);
        else if (k == "enabledffvalidate") g_EnableDffValidate = (n != 0);
        else if (k == "enablenonpedguard") { g_EnableNonPedGuard = (n != 0); hasNP = true; }
        else if (k == "enableautoblacklist") g_EnableAutoBlacklist = (n != 0);
        else if (k == "enableliveswap") g_EnableLiveSwap = (n != 0);
        else if (k == "enablelogging" || k == "enablemissinglog") g_EnableLogging = (n != 0);
        else if (k == "logpedideid") g_LogPedIdeID = (n != 0);
        else if (k == "logredirects") g_LogRedirects = (n != 0);
        else if (k == "logspecialrequests") g_LogSpecialRequests = (n != 0);
        else if (k == "logvbufabovekb" && n >= 0 && n <= 4096) g_LogVBufAboveKB = (uint32_t)n;
        else if (k == "enablehudmessages") g_EnableHudMessages = (n != 0);
    }
    fclose(f);
    if (g_SafeVBufCap && g_MaxVBufKB > 1024u) g_MaxVBufKB = 1016u;
    if (!hasNP) WriteFullIni(p);
}

static void LoadRedirectList() {
    std::string s = g_ExtraDir + "/ped_redirect.txt", r = g_ConfigDir + "/ped_redirect.txt";
    g_RedirectPath = FileExists(s) ? s : (FileExists(r) ? r : s);
    FILE* f = fopen(g_RedirectPath.c_str(), "r");
    if (!f) { EnsureDirExists(g_ExtraDir); f = fopen(s.c_str(), "w"); if (f) { fprintf(f, "default=wfybe\n"); fclose(f); } return; }
    char buf[256];
    while (fgets(buf, sizeof(buf), f)) {
        std::string l = Trim(buf); if (l.empty() || l[0] == '#' || l[0] == ';') continue;
        size_t eq = l.find('='); if (eq == std::string::npos) continue;
        std::string o = StripDff(Trim(l.substr(0, eq))), rp = StripDff(Trim(l.substr(eq + 1)));
        if (o.empty() || rp.empty()) continue;
        if (o == "default") g_DefaultFallback = rp; else g_RedirectMap[o] = rp;
    }
    fclose(f);
}

static void LoadBadModelsList() {
    EnsureDirExists(g_ExtraDir); g_BadListPath = g_ExtraDir + "/bad_models.txt";
    FILE* f = fopen(g_BadListPath.c_str(), "r");
    if (!f) { f = fopen(g_BadListPath.c_str(), "w"); if (f) { fprintf(f, "# PedRedirect v2.9.2 Crash-Guard\n"); fclose(f); } return; }
    char buf[256];
    while (fgets(buf, sizeof(buf), f)) {
        std::string l = Trim(buf); if (l.empty() || l[0] == '#' || l[0] == ';') continue;
        size_t cp = l.find('#'); std::string rs = (cp != std::string::npos) ? Trim(l.substr(cp + 1)) : "BLACKLISTED";
        if (cp != std::string::npos) l = Trim(l.substr(0, cp));
        std::string n = StripDff(l);
        if (!n.empty() && !IsSafeFallbackName(n)) { g_BadModels.insert(n); g_BadReasons[n] = rs; }
    }
    fclose(f);
}

static uint16_t GetEntityModelId(void* e) { return (!e || g_ModelIndexOffset < 0) ? 0xFFFFu : *(uint16_t*)((uintptr_t)e + (uintptr_t)g_ModelIndexOffset); }
static bool IsEntityBaseCJ(void* e, uint16_t id) { return id == 0 || (g_ModelIndexOffset < 0 && FindPlayerPed_Fn && e == FindPlayerPed_Fn(-1) && (g_LastSpecialModel.empty() || g_LastSpecialModel == "player")); }
static std::string GetModelNameFromEntity(void* e, bool) {
    if (!e) return ""; uint16_t id = GetEntityModelId(e); if (id == 0xFFFFu) return ""; if (id == 0) return "player";
    if (id >= 290 && id <= 299) { int s = (int)id - 289; return !g_SpecialSlotToName[s].empty() ? g_SpecialSlotToName[s] : g_LastSpecialModel; }
    if (id >= 300 && id <= 319) { int c = (int)id - 300; return (c >= 0 && c < 24 && !g_CutsceneSlotToName[c].empty()) ? g_CutsceneSlotToName[c] : g_LastCutsceneModel; }
    auto it = g_PedIdToInfo.find((int)id); return (it != g_PedIdToInfo.end()) ? it->second.finalName : "";
}
static bool ServeFallbackDff(const std::string& orig, const std::string& logP, const std::string& hudR, uint32_t& outO, uint32_t& outS) {
    if (!g_EnableMissingFallback) return false;
    auto fb = g_ImgDffMap.find(g_DefaultFallback);
    if (fb != g_ImgDffMap.end()) { outO = fb->second.packedOffset; outS = fb->second.streamingSize; LogOnce("FB_" + orig, logP + " -> " + g_DefaultFallback); ShowHudMsg(hudR + ": " + orig + " -> " + g_DefaultFallback); return true; }
    auto em = g_ImgDffMap.find("male01");
    if (em != g_ImgDffMap.end()) { outO = em->second.packedOffset; outS = em->second.streamingSize; return true; }
    return false;
}

static void HandleCaughtModelCrash(const char* phase, bool fromSig, uint32_t vbuf) {
    std::string sus = g_CurrRenderModel;
    if (sus.empty() && g_CurrRenderModelId >= 290 && g_CurrRenderModelId <= 299) sus = g_LastSpecialModel;
    else if (sus.empty() && g_CurrRenderModelId >= 300 && g_CurrRenderModelId <= 319) { int c = (int)g_CurrRenderModelId - 300; sus = (c >= 0 && c < 24 && !g_CutsceneSlotToName[c].empty()) ? g_CutsceneSlotToName[c] : g_LastCutsceneModel; }
    char det[128]; uint32_t kb = vbuf / 1024u;
    if (fromSig) snprintf(det, sizeof(det), "SIG%d_%s_VBUF:%uKB", (int)g_CaughtSignal, phase, kb);
    else snprintf(det, sizeof(det), "VBUF_OVERFLOW:%uKB", kb);
    if (!sus.empty() && !IsSafeFallbackName(sus)) {
        AddBadModel(sus, det, true);
        LogOnce("CRASH_" + sus, "[CRASH SAVED] '" + sus + "' (" + std::string(det) + ") -> " + g_DefaultFallback);
        ShowHudMsg("Crash Saved: " + sus + " -> " + g_DefaultFallback);
    }
}

static bool GuardedCallVoid1(void (*fn)(void*), void* a) {
    if (!g_EnableCrashCatcher || !g_SigInstalled || g_JumpDepth >= MAX_JUMP_DEPTH) { fn(a); return true; }
    int idx = (int)g_JumpDepth; g_GuardTid = GetCurrentTid();
    if (sigsetjmp(g_JumpStack[idx], 0) == 0) { g_JumpDepth = idx + 1; fn(a); g_JumpDepth = idx; return true; }
    g_JumpDepth = idx; return false;
}
static bool GuardedCallVisSort(bool (*fn)(void*, float), void* e, float d, bool* r) {
    if (!g_EnableCrashCatcher || !g_SigInstalled || g_JumpDepth >= MAX_JUMP_DEPTH) { *r = fn(e, d); return true; }
    int idx = (int)g_JumpDepth; g_GuardTid = GetCurrentTid();
    if (sigsetjmp(g_JumpStack[idx], 0) == 0) { g_JumpDepth = idx + 1; *r = fn(e, d); g_JumpDepth = idx; return true; }
    g_JumpDepth = idx; *r = false; return false;
}
static bool GuardedCallOglInst(void* (*fn)(void*, void*, void**, void*, int, void*), void* a1, void* a2, void** a3, void* a4, int a5, void* a6, void** r) {
    if (!g_EnableCrashCatcher || !g_SigInstalled || g_JumpDepth >= MAX_JUMP_DEPTH) { *r = fn(a1, a2, a3, a4, a5, a6); return true; }
    int idx = (int)g_JumpDepth; g_GuardTid = GetCurrentTid();
    if (sigsetjmp(g_JumpStack[idx], 0) == 0) { g_JumpDepth = idx + 1; *r = fn(a1, a2, a3, a4, a5, a6); g_JumpDepth = idx; return true; }
    g_JumpDepth = idx; *r = nullptr; return false;
}
static bool GuardedSetModel(void* ped, uint16_t curId, unsigned int newId) {
    if (g_ModelIndexOffset < 0 || !PedSetModelIndex) return false;
    uint16_t* p = (uint16_t*)((uintptr_t)ped + (uintptr_t)g_ModelIndexOffset); if (*p != curId) return false;
    if (!g_EnableCrashCatcher || !g_SigInstalled || g_JumpDepth >= MAX_JUMP_DEPTH) { if (CEntity_DeleteRwObject) CEntity_DeleteRwObject(ped); *p = 0xFFFFu; PedSetModelIndex(ped, newId); return true; }
    int idx = (int)g_JumpDepth; g_GuardTid = GetCurrentTid();
    if (sigsetjmp(g_JumpStack[idx], 0) == 0) { g_JumpDepth = idx + 1; if (CEntity_DeleteRwObject) CEntity_DeleteRwObject(ped); *p = 0xFFFFu; PedSetModelIndex(ped, newId); g_JumpDepth = idx; return true; }
    g_JumpDepth = idx; return false;
}
static void TryLiveSwapBadPed(void* ped) {
    if (!g_EnableLiveSwap || g_InLiveSwap || !ped || g_ModelIndexOffset < 0 || !PedSetModelIndex || !RequestModel) return;
    uint16_t id = GetEntityModelId(ped); if (id == 0 || id == 0xFFFFu) return;
    int fbId = GetFallbackPedModelId(); if (fbId <= 0 || (int)id == fbId) return;
    std::string mn = GetModelNameFromEntity(ped, false);
    if (mn.empty() || !IsBadModel(mn) || IsSafeFallbackName(mn)) return;
    g_InLiveSwap = true; RequestModel(fbId, 0);
    if (GuardedSetModel(ped, id, (unsigned int)fbId) && id >= 290 && id <= 299) { int s = (int)id - 289; if (s >= 1 && s <= 10) g_SpecialSlotToName[s] = g_DefaultFallback; }
    g_InLiveSwap = false;
}

static void HookOf_PedSetModelIndex(void* ped, unsigned int modelIndex) {
    if (g_EnableNonPedGuard && !IsValidPedModelId(modelIndex)) {
        int fbId = GetFallbackPedModelId();
        LogOnce("NONPED_ID_" + std::to_string(modelIndex), "[NON-PED ID BLOCKED] ID " + std::to_string(modelIndex) + " -> " + g_DefaultFallback);
        ShowHudMsg("Warning: Non-Ped ID " + std::to_string(modelIndex) + " -> " + g_DefaultFallback);
        if (RequestModel && fbId > 0) RequestModel(fbId, 0);
        modelIndex = (unsigned int)(fbId > 0 ? fbId : 7);
    }
    if (g_ModelIndexOffset < 0 && ped && modelIndex >= 7u && modelIndex <= 299u) {
        uint8_t bef[0x34]; memcpy(bef, (uint8_t*)ped + 0x14, sizeof(bef));
        PedSetModelIndex(ped, modelIndex);
        uint16_t t = (uint16_t)modelIndex; int ex = -1, co = -1, cc = 0;
        for (int o = 0x14; o <= 0x46; o += 2) {
            uint16_t b = *(uint16_t*)(bef + (o - 0x14)), a = *(uint16_t*)((uint8_t*)ped + o);
            if (a == t && b == 0xFFFFu) { ex = o; break; }
            if (a == t && b != t) { co = o; cc++; }
        }
        if (ex >= 0) g_ModelIndexOffset = ex;
        else if (cc == 1 && co >= 0) { if (co == g_ModelOffCandidate) { if (++g_ModelOffConfirmCnt >= 2) g_ModelIndexOffset = co; } else { g_ModelOffCandidate = co; g_ModelOffConfirmCnt = 1; } }
        return;
    }
    if (g_EnableCrashCatcher && g_SigInstalled && !g_InLiveSwap && ped && modelIndex >= 1u && modelIndex <= 319u && g_JumpDepth < MAX_JUMP_DEPTH) {
        int idx = (int)g_JumpDepth; g_GuardTid = GetCurrentTid();
        if (sigsetjmp(g_JumpStack[idx], 0) == 0) { g_JumpDepth = idx + 1; PedSetModelIndex(ped, modelIndex); g_JumpDepth = idx; return; }
        g_JumpDepth = idx; g_CurrRenderModelId = (uint16_t)modelIndex; g_CurrRenderModel = GetModelNameFromEntity(ped, modelIndex >= 300u);
        HandleCaughtModelCrash("SET_MODEL_INDEX", true, 0); return;
    }
    PedSetModelIndex(ped, modelIndex);
}

#pragma pack(push, 1)
struct RawImgHeader { char magic[4]; uint32_t count; };
struct RawDirEntry  { uint32_t offset; uint16_t streamingSize; uint16_t archiveSize; char name[24]; };
#pragma pack(pop)

DECL_HOOKv(LoadCdDirectory, const char* filename, int archiveId) {
    LoadCdDirectory(filename, archiveId);
    if (!filename) return; if (g_BaseDirs.empty()) BuildBaseDirs();
    std::string rel = filename; for (char& c : rel) if (c == '\\') c = '/'; while (!rel.empty() && rel[0] == '/') rel.erase(0, 1);
    bool isCustom = (ToLower(rel).find("custom.img") != std::string::npos); bool isCutImg = (ToLower(rel).find("cutscene.img") != std::string::npos);
    FILE* fp = fopen(rel.c_str(), "rb");
    if (!fp) for (const auto& b : g_BaseDirs) if ((fp = OpenCaseInsensitive(b, rel))) break;
    if (!fp) return;
    RawImgHeader hdr; int added = 0;
    if (fread(&hdr, 1, sizeof(hdr), fp) == sizeof(hdr) && memcmp(hdr.magic, "VER2", 4) == 0 && hdr.count < 200000) {
        std::vector<RawDirEntry> ents(hdr.count); size_t got = fread(ents.data(), sizeof(RawDirEntry), hdr.count, fp);
        for (size_t i = 0; i < got; ++i) {
            auto& e = ents[i]; if (!e.streamingSize) continue; e.name[23] = '\0';
            std::string fn = ToLower(e.name);
            if (fn.size() > 4 && fn.compare(fn.size() - 4, 4, ".dff") == 0) {
                std::string base = fn.substr(0, fn.size() - 4);
                auto ex = g_ImgDffMap.find(base); if (ex != g_ImgDffMap.end() && ex->second.isCustom && !isCustom) continue;
                bool hasSkin = true;
                if ((isCustom || isCutImg) && (g_EnableDffValidate || g_EnableNonPedGuard) && !IsSafeFallbackName(base)) {
                    std::string rs;
                    if (!ValidateDffAndCheckSkin(fp, e.offset, e.streamingSize, g_EnableNonPedGuard, hasSkin, rs)) { AddBadModel(base, rs, false); continue; }
                }
                g_ImgDffMap[base] = { (e.offset & 0x00FFFFFFu) | (((uint32_t)archiveId & 0xFFu) << 24), e.streamingSize, isCustom, hasSkin };
                added++;
            }
        }
    }
    fclose(fp);
    WriteLogRaw("[IMG INDEXED] " + std::string(filename) + ": " + std::to_string(added) + " DFFs");
}
DECL_HOOK(int, LoadPedObject, const char* line) {
    if (!line) return LoadPedObject(line);
    int id = -1, con = 0; char m[64] = {0}, t[64] = {0};
    if (sscanf(line, " %d , %63[^, \t] , %63[^, \t] %n", &id, m, t, &con) >= 3) {
        std::string om = ToLower(m); if (IsReservedPedSlot(id, om)) return LoadPedObject(line);
        std::string ot = ToLower(t), fm = g_EnableRegularPedRedirect ? ResolveRedirect(om) : om;
        if (IsBadModel(fm) && !IsSafeFallbackName(fm)) fm = g_DefaultFallback;
        std::string ft = (fm != om && ot == om) ? fm : ot;
        g_PedIdToInfo[id] = { om, fm }; g_PedNameToId[om] = id;
        if (fm != om) return LoadPedObject((std::to_string(id) + ", " + fm + ", " + ft + (line + con)).c_str());
    }
    return LoadPedObject(line);
}

DECL_HOOKv(RequestSpecialModel, int slot, const char* name, int flags) {
    if (!name) { RequestSpecialModel(slot, name, flags); return; }
    bool isCs = (slot >= 300 && slot <= 319);
    std::string orig = StripDff(name);
    std::string tgt = (isCs ? g_EnableCutsceneRedirect : g_EnableSpecialRedirect) ? ResolveRedirect(orig) : orig;
    if (IsBadModel(tgt) && !IsSafeFallbackName(tgt)) tgt = g_DefaultFallback;
    if (g_EnableNonPedGuard && !isCs && !IsSafeFallbackName(tgt)) {
        auto it = g_ImgDffMap.find(tgt);
        if (it != g_ImgDffMap.end() && !it->second.hasPedSkin) {
            LogOnce("NONPED_SP_" + tgt, "[NON-PED DFF BLOCKED] '" + tgt + "' -> " + g_DefaultFallback);
            ShowHudMsg("Warning: Non-Ped DFF '" + tgt + "' -> " + g_DefaultFallback);
            tgt = g_DefaultFallback;
        }
    }
    if (isCs) { int c = slot - 300; if (c >= 0 && c < 24) g_CutsceneSlotToName[c] = tgt; g_LastCutsceneModel = tgt; }
    else { int s = (slot >= 290 && slot <= 299) ? (slot - 289) : slot; if (s >= 1 && s <= 10) g_SpecialSlotToName[s] = tgt; g_LastSpecialModel = tgt; }
    if (g_LogSpecialRequests && !isCs) WriteLogRaw("[LOAD SPECIAL] " + orig + " -> " + tgt); g_CurrSpecialOrig = orig; g_CurrSpecialTarget = tgt; g_CurrSpecialIsCutscene = isCs;
    RequestSpecialModel(slot, isCs ? name : tgt.c_str(), flags);
    g_CurrSpecialOrig.clear(); g_CurrSpecialTarget.clear(); g_CurrSpecialIsCutscene = false;
}

DECL_HOOK(bool, DirectoryFindItem, void* self, const char* name, uint32_t& outO, uint32_t& outS) {
    if (name && ms_pExtraObjectsDir && self == *ms_pExtraObjectsDir) {
        std::string ln = ToLower(name);
        if (!EndsWith(ln, ".cut") && !EndsWith(ln, ".ifp") && !EndsWith(ln, ".txd") && !EndsWith(ln, ".dat")) {
            std::string cn = StripDff(ln), tgt = g_EnableCutsceneRedirect ? ResolveRedirect(cn) : cn;
            bool badName = cn.empty();
            for (unsigned char c : cn) { if (c < 32u || c >= 127u) { badName = true; break; } }
            if (badName) return ServeFallbackDff("invalid_name", "[GARBAGE NAME BLOCKED]", "Blocked", outO, outS);
            if (IsBadModel(tgt) && !IsSafeFallbackName(tgt)) return ServeFallbackDff(tgt, "[BAD MODEL] " + tgt, "Blocked", outO, outS);
            if (g_CurrSpecialTarget.empty()) g_LastCutsceneModel = tgt;
            auto serve = [&](const std::string& k) -> int {
                auto it = g_ImgDffMap.find(k); if (it == g_ImgDffMap.end()) return 0;
                if (g_EnableNonPedGuard && !g_CurrSpecialIsCutscene && !g_CurrSpecialTarget.empty() && !it->second.hasPedSkin && !IsSafeFallbackName(k)) {
                    ServeFallbackDff(k, "[NON-PED DFF] " + k, "Non-Ped DFF", outO, outS); return 2;
                }
                outO = it->second.packedOffset; outS = it->second.streamingSize; return 1;
            };
            if (tgt != cn) { if (serve(tgt) > 0) return true; if (DirectoryFindItem(self, (tgt + ".dff").c_str(), outO, outS)) return true; }
            if (serve(tgt) > 0) return true;
            if (DirectoryFindItem(self, name, outO, outS)) return true;
            return ServeFallbackDff(cn, "[MISSING] " + cn, "Missing", outO, outS);
        }
    }
    return DirectoryFindItem(self, name, outO, outS);
}

static void HookOf_RequestModel(int id, int flags) {
    if (id <= 0 || (id >= 290 && id <= 319)) { RequestModel(id, flags); return; }
    if (!g_InLiveSwap && !g_ImgDffMap.empty()) {
        auto it = g_PedIdToInfo.find(id);
        if (it != g_PedIdToInfo.end() && !IsReservedPedSlot(id, it->second.origName)) {
            auto img = g_ImgDffMap.find(it->second.finalName);
            bool miss = (img == g_ImgDffMap.end()), bad = IsBadModel(it->second.finalName) && !IsSafeFallbackName(it->second.finalName);
            bool nonPed = false;
            if ((miss && g_EnableMissingFallback) || bad || nonPed) {
                if (nonPed) { LogOnce("NONPED_REG_" + it->second.finalName, "[NON-PED DFF BLOCKED] " + it->second.finalName); ShowHudMsg("Warning: Non-Ped '" + it->second.finalName + "' -> " + g_DefaultFallback); }
                int fb = GetFallbackPedModelId(); if (fb >= 0 && fb != id) { RequestModel(fb, flags); return; }
            }
        }
    }
    RequestModel(id, flags);
}

DECL_HOOKv(PedRender, void* ped) {
    std::string pm = g_CurrRenderModel; uint16_t pi = g_CurrRenderModelId; bool pc = g_CurrRenderIsCJ;
    uint16_t id = GetEntityModelId(ped); bool cj = IsEntityBaseCJ(ped, id); std::string mn = cj ? "player" : GetModelNameFromEntity(ped, false);
    if ((g_EnableVBufGuard || g_EnableCrashCatcher) && !cj && !mn.empty() && IsBadModel(mn) && !IsSafeFallbackName(mn)) return;
    g_CurrRenderModel = mn; g_CurrRenderModelId = id; g_CurrRenderIsCJ = cj; g_LastVBufAttempt = 0; g_InPedRender++;
    bool ok = GuardedCallVoid1(PedRender, ped); g_InPedRender--;
    if (!ok) HandleCaughtModelCrash("PED_RENDER", true, g_LastVBufAttempt);
    g_CurrRenderModel = pm; g_CurrRenderModelId = pi; g_CurrRenderIsCJ = pc;
}

DECL_HOOKv(EntityRender, void* e) {
    uint16_t id = GetEntityModelId(e); if (id < 1 || id > 319 || g_InPedRender > 0) { EntityRender(e); return; }
    bool cs = (id >= 300); std::string pm = g_CurrRenderModel, mn = GetModelNameFromEntity(e, cs); uint16_t pi = g_CurrRenderModelId; bool pc = g_CurrRenderIsCJ;
    if ((g_EnableVBufGuard || g_EnableCrashCatcher) && !mn.empty() && IsBadModel(mn) && !IsSafeFallbackName(mn)) return;
    g_CurrRenderModel = mn; g_CurrRenderModelId = id; g_CurrRenderIsCJ = false; g_LastVBufAttempt = 0;
    if (cs) g_InCutsceneRender++; else g_InPedRender++;
    bool ok = GuardedCallVoid1(EntityRender, e);
    if (cs) g_InCutsceneRender--; else g_InPedRender--;
    if (!ok) HandleCaughtModelCrash(cs ? "CUTSCENE_RENDER" : "ENTITY_PED_RENDER", true, g_LastVBufAttempt);
    g_CurrRenderModel = pm; g_CurrRenderModelId = pi; g_CurrRenderIsCJ = pc;
}

DECL_HOOK(bool, InsertEntityIntoSortedList, void* e, float d) {
    uint16_t id = GetEntityModelId(e); if (id < 1 || id > 319) return InsertEntityIntoSortedList(e, d);
    std::string mn = GetModelNameFromEntity(e, id >= 300);
    if ((g_EnableVBufGuard || g_EnableCrashCatcher) && !mn.empty() && IsBadModel(mn) && !IsSafeFallbackName(mn)) return false;
    std::string pm = g_CurrRenderModel; uint16_t pi = g_CurrRenderModelId; bool pc = g_CurrRenderIsCJ;
    g_CurrRenderModel = mn; g_CurrRenderModelId = id; g_CurrRenderIsCJ = false;
    bool r = false; if (!GuardedCallVisSort(InsertEntityIntoSortedList, e, d, &r)) { HandleCaughtModelCrash("VIS_SORT", true, g_LastVBufAttempt); r = false; }
    g_CurrRenderModel = pm; g_CurrRenderModelId = pi; g_CurrRenderIsCJ = pc; return r;
}

DECL_HOOK(void*, RxOpenGLInstance, void* a1, void* a2, void** rep, void* a4, int a5, void* a6) {
    if (g_InPedRender <= 0 && g_InCutsceneRender <= 0) return RxOpenGLInstance(a1, a2, rep, a4, a5, a6);
    bool ph = g_VBufOverflowHit; uint32_t pb = g_VBufOverflowBytes; g_VBufOverflowHit = false; g_VBufOverflowBytes = 0;
    void* ret = nullptr; bool ok = g_EnableCrashCatcher ? GuardedCallOglInst(RxOpenGLInstance, a1, a2, rep, a4, a5, a6, &ret) : ((ret = RxOpenGLInstance(a1, a2, rep, a4, a5, a6)), true);
    bool hit = g_VBufOverflowHit; uint32_t hb = g_VBufOverflowBytes; g_VBufOverflowHit = ph; g_VBufOverflowBytes = pb;
    if (!ok) { if (rep) *rep = nullptr; HandleCaughtModelCrash("OPENGL_INSTANCE", true, g_LastVBufAttempt); return nullptr; }
    if (hit) { if (rep) *rep = nullptr; HandleCaughtModelCrash("VBUF_LIMIT", false, hb); return nullptr; }
    return ret;
}

DECL_HOOKv(RQVertexBufferUpdate, void* self, const void* data, unsigned int size) {
    if ((g_InPedRender > 0 || g_InCutsceneRender > 0) && g_CurrRenderModelId != 0xFFFFu) {
        g_LastVBufAttempt = (uint32_t)size; uint32_t kb = (uint32_t)size / 1024u;
        if (g_LogVBufAboveKB > 0 && kb >= g_LogVBufAboveKB) LogOnce("VBUF_" + g_CurrRenderModel + "_" + std::to_string(kb), "[VBUF INFO] '" + g_CurrRenderModel + "' " + std::to_string(kb) + " KB");
        if (g_EnableVBufGuard && !(g_SkipPlayerCJGuard && g_CurrRenderIsCJ) && size > g_MaxVBufKB * 1024u) { g_VBufOverflowHit = true; g_VBufOverflowBytes = (uint32_t)size; return; }
    }
    RQVertexBufferUpdate(self, data, size);
}

DECL_HOOKv(EntityUpdateAnim, void* e) {
    uint16_t id = GetEntityModelId(e); if (id < 1 || id > 319) { EntityUpdateAnim(e); return; }
    std::string mn = GetModelNameFromEntity(e, id >= 300);
    if ((g_EnableVBufGuard || g_EnableCrashCatcher) && !mn.empty() && IsBadModel(mn) && !IsSafeFallbackName(mn)) return;
    std::string pm = g_CurrRenderModel; uint16_t pi = g_CurrRenderModelId;
    g_CurrRenderModel = mn; g_CurrRenderModelId = id;
    if (!GuardedCallVoid1(EntityUpdateAnim, e)) HandleCaughtModelCrash("UPDATE_ANIM", true, 0);
    g_CurrRenderModel = pm; g_CurrRenderModelId = pi;
}
DECL_HOOKv(ScriptResMgrSave, void* self) {
    if (!GuardedCallVoid1(ScriptResMgrSave, self)) {
        WriteLogRaw("[SAVE GUARD] Caught SIG" + std::to_string((int)g_CaughtSignal) + " in CScriptResourceManager::Save() - prevented!");
        ShowHudMsg("Auto-Save Crash Prevented!");
    }
}
DECL_HOOKv(PedProcessControl, void* p) { TryLiveSwapBadPed(p); PedProcessControl(p); }
DECL_HOOKv(PlayerProcessControl, void* p) { TryLiveSwapBadPed(p); PlayerProcessControl(p); }
extern "C" void OnAllModsLoaded() { InstallSignalHandlerOnce(); }

extern "C" void OnModLoad() {
    g_ConfigDir = aml->GetConfigPath(); while (!g_ConfigDir.empty() && (g_ConfigDir.back() == '/' || g_ConfigDir.back() == '\\')) g_ConfigDir.pop_back();
    LoadIniSettings(); g_ExtraDir = g_ConfigDir + "/" + g_SubFolderName; EnsureDirExists(g_ExtraDir); g_LogFilePath = g_ExtraDir + "/missing_models.log";
    LoadRedirectList(); LoadBadModelsList();
    if (g_EnableLogging) { FILE* f = fopen(g_LogFilePath.c_str(), "w"); if (f) { fprintf(f, "=== PedRedirect v2.9.2 (NonPedGuard:%d | VBuf:%uKB | SafeCap:%d) ===\n", g_EnableNonPedGuard, g_MaxVBufKB, g_SafeVBufCap); fclose(f); } }
    void* h = aml->GetLibHandle("libGTASA.so"); if (!h) return;
    SET_TO(ms_pExtraObjectsDir, aml->GetSym(h, "_ZN10CStreaming19ms_pExtraObjectsDirE"));
    SET_TO(StorageRootBuffer, aml->GetSym(h, "StorageRootBuffer"));
    SET_TO(CEntity_DeleteRwObject, aml->GetSym(h, "_ZN7CEntity14DeleteRwObjectEv"));
    SET_TO(FindPlayerPed_Fn, aml->GetSym(h, "_Z13FindPlayerPedi"));
    uintptr_t symHud = aml->GetSym(h, "_ZN4CHud14SetHelpMessageEPKcPtbbbj"); if (!symHud) symHud = aml->GetSym(h, "_ZN4CHud14SetHelpMessageEPKcPtbbb");
    SET_TO(Hud_SetHelpMessage, symHud);
    PreloadPedsIdeFallback();
    auto H = [&](const char* s) { return aml->GetSym(h, s); };
    uintptr_t s;
    if ((s = H("_ZN10CStreaming15LoadCdDirectoryEPKci"))) HOOK(LoadCdDirectory, s);
    if ((s = H("_ZN11CFileLoader13LoadPedObjectEPKc"))) HOOK(LoadPedObject, s);
    if ((s = H("_ZN10CStreaming19RequestSpecialModelEiPKci"))) HOOK(RequestSpecialModel, s);
    if ((s = H("_ZNK10CDirectory8FindItemEPKcRjS2_")) || (s = H("_ZN10CDirectory8FindItemEPKcRjS2_"))) HOOK(DirectoryFindItem, s);
    if ((s = H("_ZN10CStreaming12RequestModelEii"))) HOOK(RequestModel, s);
    if ((s = H("_ZN4CPed13SetModelIndexEj")) || (s = H("_ZN7CEntity13SetModelIndexEj"))) HOOK(PedSetModelIndex, s);
    if (g_EnableVBufGuard || g_EnableCrashCatcher) {
        if ((s = H("_ZN4CPed6RenderEv"))) HOOK(PedRender, s);
        if ((s = H("_ZN7CEntity6RenderEv"))) HOOK(EntityRender, s);
        if ((s = H("_ZN7CEntity10UpdateAnimEv"))) HOOK(EntityUpdateAnim, s);
        if ((s = H("_ZN22CScriptResourceManager4SaveEv"))) HOOK(ScriptResMgrSave, s);
        if ((s = H("_ZN18CVisibilityPlugins26InsertEntityIntoSortedListEP7CEntityf"))) HOOK(InsertEntityIntoSortedList, s);
        if ((s = H("_Z17_rxOpenGLInstancePvS_PP10RwResEntryP12RpMeshHeaderiPFiS_P24RxOpenGLMeshInstanceDataiiE"))) HOOK(RxOpenGLInstance, s);
        if ((s = H("_ZN14RQVertexBuffer6UpdateEPKvj"))) HOOK(RQVertexBufferUpdate, s);
    }
    if (g_EnableLiveSwap) {
        if ((s = H("_ZN4CPed14ProcessControlEv"))) HOOK(PedProcessControl, s);
        if ((s = H("_ZN10CPlayerPed14ProcessControlEv"))) HOOK(PlayerProcessControl, s);
    }
}
