#include <mod/amlmod.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cctype>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>

MYMOD(net.aryan.pedredirect, PedRedirect, 1.3, Aryan)
NEEDGAME(com.rockstargames.gtasa)

// --- Settings ---
static bool g_EnableRedirect   = true;
static bool g_EnableMissingLog = true;
static bool g_LogPedIdeID      = true;

static std::string g_ConfigDir;
static std::string g_LogFilePath;
static std::string g_DefaultFallback = "bfost";

// --- Data Maps ---
struct ImgEntry {
    uint32_t packedOffset;
    uint16_t streamingSize;
};

struct PedInfo {
    std::string origName;
    std::string finalName;
};

static std::unordered_map<std::string, std::string> g_RedirectMap;
static std::unordered_map<std::string, ImgEntry>    g_ImgDffMap;
static std::unordered_map<int, PedInfo>             g_PedIdToInfo;
static std::unordered_map<std::string, int>         g_PedNameToId;
static std::unordered_set<std::string>              g_LoggedMissing;

static std::string g_CurrSpecialOrig;
static std::string g_CurrSpecialTarget;

// --- Engine Pointers ---
static void** ms_pExtraObjectsDir = nullptr;
static void* (*FileMgr_OpenFile)(const char*, const char*) = nullptr;
static int   (*FileMgr_Read)(void*, void*, int) = nullptr;
static int   (*FileMgr_CloseFile)(void*) = nullptr;
static void  (*Hud_SetHelpMessage)(const char*, uint16_t*, bool, bool, bool, uint32_t) = nullptr;

// --- Utils ---
static std::string ToLower(std::string s) {
    for (char& c : s) c = (char)std::tolower((unsigned char)c);
    return s;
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

static void WriteLogRaw(const std::string& line) {
    if (!g_EnableMissingLog) return;
    FILE* f = fopen(g_LogFilePath.c_str(), "a");
    if (f) {
        fprintf(f, "%s\n", line.c_str());
        fflush(f);
        fclose(f);
    }
}

static void LogMissing(const std::string& key, const std::string& line) {
    if (!g_EnableMissingLog) return;
    if (g_LoggedMissing.find(key) != g_LoggedMissing.end()) return;
    g_LoggedMissing.insert(key);
    WriteLogRaw(line);
}

static void ShowHudMsg(const std::string& msg) {
    if (!Hud_SetHelpMessage) return;
    uint16_t u16[256];
    size_t len = msg.size() < 255 ? msg.size() : 255;
    for (size_t i = 0; i < len; ++i) {
        u16[i] = (uint8_t)msg[i];
    }
    u16[len] = 0;
    Hud_SetHelpMessage("PR_MSG", u16, true, false, false, 0);
}

static void LoadIniSettings() {
    std::string iniPath = g_ConfigDir + "/PedRedirect.ini";
    FILE* f = fopen(iniPath.c_str(), "r");
    if (!f) {
        f = fopen(iniPath.c_str(), "w");
        if (f) {
            fprintf(f,
                "[Settings]\n"
                "EnableRedirect = 1\n"
                "EnableMissingLog = 1\n"
                "LogPedIdeID = 1\n"
            );
            fclose(f);
        }
        return;
    }

    char buf[256];
    while (fgets(buf, sizeof(buf), f)) {
        std::string line = Trim(buf);
        if (line.empty() || line[0] == ';' || line[0] == '#' || line[0] == '[') continue;
        size_t eq = line.find('=');
        if (eq == std::string::npos) continue;

        std::string key = ToLower(Trim(line.substr(0, eq)));
        std::string val = Trim(line.substr(eq + 1));
        int num = atoi(val.c_str());

        if (key == "enableredirect")        g_EnableRedirect   = (num != 0);
        else if (key == "enablemissinglog") g_EnableMissingLog = (num != 0);
        else if (key == "logpedideid")      g_LogPedIdeID      = (num != 0);
    }
    fclose(f);
}

static void LoadRedirectList() {
    std::string txtPath = g_ConfigDir + "/ped_redirect.txt";
    FILE* f = fopen(txtPath.c_str(), "r");
    if (!f) {
        f = fopen(txtPath.c_str(), "w");
        if (f) {
            fprintf(f,
                "default=babu\n"
                "# Format: original_model=replacement_model (lowercase)\n"
                "# Example:\n"
                "# bbthin=bfyri\n"
                "# smoke=bmybe\n"
            );
            fclose(f);
        }
        return;
    }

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

// --- HOOK 1: Index all valid (non-corrupt) .dff from every loaded .img ---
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

static int IndexFromCFileMgr(const char* filename, int archiveId) {
    if (!FileMgr_OpenFile || !FileMgr_Read || !FileMgr_CloseFile) return -1;
    void* fp = FileMgr_OpenFile(filename, "rb");
    if (!fp) return -1;

    RawImgHeader hdr;
    int added = 0;
    if (FileMgr_Read(fp, &hdr, sizeof(hdr)) == (int)sizeof(hdr) &&
        memcmp(hdr.magic, "VER2", 4) == 0 && hdr.count < 200000) {
        RawDirEntry ent;
        for (uint32_t i = 0; i < hdr.count; ++i) {
            if (FileMgr_Read(fp, &ent, sizeof(ent)) != (int)sizeof(ent)) break;
            if (ent.streamingSize == 0) continue;

            ent.name[23] = '\0';
            std::string fname = ToLower(ent.name);
            size_t len = fname.size();
            if (len > 4 && fname.compare(len - 4, 4, ".dff") == 0) {
                std::string base = fname.substr(0, len - 4);
                ImgEntry ie;
                ie.packedOffset = (ent.offset & 0x00FFFFFFu) | (((uint32_t)archiveId & 0xFFu) << 24);
                ie.streamingSize = ent.streamingSize;
                g_ImgDffMap[base] = ie;
                added++;
            }
        }
    }
    FileMgr_CloseFile(fp);
    return added;
}

static int IndexFromPosix(const char* filename, int archiveId) {
    std::string rel = filename;
    for (char& c : rel) if (c == '\\') c = '/';

    std::string dataDir = aml->GetDataPath();
    std::string candidates[3] = {
        rel,
        dataDir + "/" + rel,
        dataDir + "/" + ToLower(rel)
    };

    FILE* fp = nullptr;
    for (int i = 0; i < 3; ++i) {
        fp = fopen(candidates[i].c_str(), "rb");
        if (fp) break;
    }
    if (!fp) return -1;

    RawImgHeader hdr;
    int added = 0;
    if (fread(&hdr, 1, sizeof(hdr), fp) == sizeof(hdr) &&
        memcmp(hdr.magic, "VER2", 4) == 0 && hdr.count < 200000) {
        RawDirEntry ent;
        for (uint32_t i = 0; i < hdr.count; ++i) {
            if (fread(&ent, 1, sizeof(ent), fp) != sizeof(ent)) break;
            if (ent.streamingSize == 0) continue;

            ent.name[23] = '\0';
            std::string fname = ToLower(ent.name);
            size_t len = fname.size();
            if (len > 4 && fname.compare(len - 4, 4, ".dff") == 0) {
                std::string base = fname.substr(0, len - 4);
                ImgEntry ie;
                ie.packedOffset = (ent.offset & 0x00FFFFFFu) | (((uint32_t)archiveId & 0xFFu) << 24);
                ie.streamingSize = ent.streamingSize;
                g_ImgDffMap[base] = ie;
                added++;
            }
        }
    }
    fclose(fp);
    return added;
}

DECL_HOOKv(LoadCdDirectory, const char* filename, int archiveId) {
    LoadCdDirectory(filename, archiveId);
    if (!filename) return;

    int added = IndexFromCFileMgr(filename, archiveId);
    if (added < 0) {
        added = IndexFromPosix(filename, archiveId);
    }

    if (added >= 0) {
        WriteLogRaw("[IMG INDEXED] " + std::string(filename) + " (ID " + std::to_string(archiveId) + "): " + std::to_string(added) + " DFFs");
    } else {
        WriteLogRaw("[IMG WARN] Could not open: " + std::string(filename) + " (ID " + std::to_string(archiveId) + ")");
    }
}

// --- HOOK 2: Regular Peds (peds.ide) ---
DECL_HOOK(int, LoadPedObject, const char* line) {
    if (!line) return LoadPedObject(line);

    int id = -1;
    char modelBuf[64] = {0};
    char txdBuf[64]   = {0};
    int consumed = 0;

    if (sscanf(line, " %d , %63[^, \t] , %63[^, \t] %n", &id, modelBuf, txdBuf, &consumed) >= 3 && id >= 0) {
        std::string origModel = ToLower(modelBuf);
        std::string origTxd   = ToLower(txdBuf);
        std::string finalModel = origModel;
        std::string finalTxd   = origTxd;
        bool replaced = false;

        if (g_EnableRedirect) {
            auto it = g_RedirectMap.find(origModel);
            if (it != g_RedirectMap.end()) {
                finalModel = it->second;
                if (origTxd == origModel) finalTxd = it->second;
                replaced = true;
            }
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

// --- HOOK 3: Special Characters Redirect ---
DECL_HOOKv(RequestSpecialModel, int slot, const char* name, int flags) {
    if (!name) {
        RequestSpecialModel(slot, name, flags);
        return;
    }

    std::string orig = StripDff(name);
    std::string target = orig;

    if (g_EnableRedirect) {
        auto it = g_RedirectMap.find(orig);
        if (it != g_RedirectMap.end()) {
            target = it->second;
            WriteLogRaw("[REDIRECT SPECIAL] " + orig + " -> " + target);
        }
    }

    g_CurrSpecialOrig   = orig;
    g_CurrSpecialTarget = target;

    RequestSpecialModel(slot, target.c_str(), flags);

    g_CurrSpecialOrig.clear();
    g_CurrSpecialTarget.clear();
}

// --- HOOK 4: Bridge Special -> Regular IMG + Default Fallback + HUD Alert ---
DECL_HOOK(bool, DirectoryFindItem, void* self, const char* name, uint32_t& outOffset, uint32_t& outSize) {
    if (DirectoryFindItem(self, name, outOffset, outSize)) {
        return true;
    }

    if (name && ms_pExtraObjectsDir && self == *ms_pExtraObjectsDir) {
        std::string cleanName = StripDff(name);
        auto it = g_ImgDffMap.find(cleanName);
        if (it != g_ImgDffMap.end()) {
            outOffset = it->second.packedOffset;
            outSize   = it->second.streamingSize;
            return true;
        }

        // Model missing/corrupt -> Log it
        std::string logLine;
        if (!g_CurrSpecialOrig.empty() && g_CurrSpecialOrig != cleanName) {
            logLine = "[MISSING SPECIAL] Requested: " + g_CurrSpecialOrig +
                      " -> Redirected: " + cleanName + " (Not found/corrupt)";
        } else {
            logLine = "[MISSING SPECIAL] Requested: " + cleanName + " (Not found/corrupt)";
        }

        // Try loading Default Fallback model
        if (!g_DefaultFallback.empty()) {
            auto fb = g_ImgDffMap.find(g_DefaultFallback);
            if (fb != g_ImgDffMap.end()) {
                outOffset = fb->second.packedOffset;
                outSize   = fb->second.streamingSize;
                LogMissing("SP_" + cleanName, logLine + " -> Fallback loaded: " + g_DefaultFallback);
                ShowHudMsg("Missing: " + cleanName + " -> Loaded: " + g_DefaultFallback);
                return true;
            }
        }

        // Emergency anti-freeze fallback to male01 if default also missing
        auto em = g_ImgDffMap.find("male01");
        if (em != g_ImgDffMap.end()) {
            outOffset = em->second.packedOffset;
            outSize   = em->second.streamingSize;
            LogMissing("SP_" + cleanName, logLine + " -> Default '" + g_DefaultFallback + "' missing! Loaded emergency: male01");
            ShowHudMsg("Missing: " + cleanName + " -> Loaded: male01");
            return true;
        }

        LogMissing("SP_" + cleanName, logLine + " -> Default '" + g_DefaultFallback + "' also missing!");
        ShowHudMsg("Missing: " + cleanName + " (No fallback!)");
    }
    return false;
}

// --- HOOK 5: Missing Regular Ped Log + Safe Fallback + HUD Alert ---
DECL_HOOKv(RequestModel, int modelId, int flags) {
    if (!g_ImgDffMap.empty()) {
        auto it = g_PedIdToInfo.find(modelId);
        if (it != g_PedIdToInfo.end()) {
            const PedInfo& info = it->second;
            if (g_ImgDffMap.find(info.finalName) == g_ImgDffMap.end()) {
                std::string logLine = "[MISSING PED] ";
                if (g_LogPedIdeID) {
                    logLine += "ID: " + std::to_string(modelId) + " | ";
                }
                if (info.origName != info.finalName) {
                    logLine += "Original: " + info.origName + " -> Redirected: " + info.finalName;
                } else {
                    logLine += "Name: " + info.origName;
                }
                logLine += " (Not found/corrupt in any IMG)";

                // Redirect regular ped request to fallback ped ID if available
                int fallbackId = -1;
                auto fbIdIt = g_PedNameToId.find(g_DefaultFallback);
                if (fbIdIt != g_PedNameToId.end() && g_ImgDffMap.find(g_DefaultFallback) != g_ImgDffMap.end()) {
                    fallbackId = fbIdIt->second;
                    logLine += " -> Fallback ID: " + std::to_string(fallbackId) + " (" + g_DefaultFallback + ")";
                }

                LogMissing("PED_" + std::to_string(modelId), logLine);
                ShowHudMsg("Missing: " + info.finalName + " -> Loaded: " + g_DefaultFallback);

                if (fallbackId >= 0 && fallbackId != modelId) {
                    RequestModel(fallbackId, flags);
                    return;
                }
            }
        }
    }
    RequestModel(modelId, flags);
}

// --- Entry Point ---
extern "C" void OnModLoad() {
    g_ConfigDir   = aml->GetConfigPath();
    g_LogFilePath = g_ConfigDir + "/missing_models.log";

    LoadIniSettings();
    if (g_EnableRedirect) {
        LoadRedirectList();
    }

    if (g_EnableMissingLog) {
        FILE* f = fopen(g_LogFilePath.c_str(), "w");
        if (f) {
            fprintf(f, "=== PedRedirect v1.3 Log ===\n");
            fprintf(f, "Rules loaded: %zu | Default fallback: %s\n", g_RedirectMap.size(), g_DefaultFallback.c_str());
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
    SET_TO(FileMgr_OpenFile,    aml->GetSym(hGTASA, "_ZN8CFileMgr8OpenFileEPKcS1_"));

    // Resolve CFileMgr::Read (check all Android manglings)
    uintptr_t symRead = aml->GetSym(hGTASA, "_ZN8CFileMgr4ReadEP7__sFILEPvi");
    if (!symRead) symRead = aml->GetSym(hGTASA, "_ZN8CFileMgr4ReadEPvS0_i");
    if (!symRead) symRead = aml->GetSym(hGTASA, "_ZN8CFileMgr4ReadEiPvi");
    if (!symRead) symRead = aml->GetSym(hGTASA, "_ZN8CFileMgr4ReadEjPvi");
    SET_TO(FileMgr_Read, symRead);

    // Resolve CFileMgr::CloseFile (check all Android manglings)
    uintptr_t symClose = aml->GetSym(hGTASA, "_ZN8CFileMgr9CloseFileEP7__sFILE");
    if (!symClose) symClose = aml->GetSym(hGTASA, "_ZN8CFileMgr9CloseFileEPv");
    if (!symClose) symClose = aml->GetSym(hGTASA, "_ZN8CFileMgr9CloseFileEi");
    if (!symClose) symClose = aml->GetSym(hGTASA, "_ZN8CFileMgr9CloseFileEj");
    SET_TO(FileMgr_CloseFile, symClose);

    // Resolve CHud::SetHelpMessage (Android UTF-16 signature)
    uintptr_t symHud = aml->GetSym(hGTASA, "_ZN4CHud14SetHelpMessageEPKcPtbbbj");
    if (!symHud) symHud = aml->GetSym(hGTASA, "_ZN4CHud14SetHelpMessageEPKcPtbbb");
    SET_TO(Hud_SetHelpMessage, symHud);

    uintptr_t symLoadCd   = aml->GetSym(hGTASA, "_ZN10CStreaming15LoadCdDirectoryEPKci");
    uintptr_t symLoadPed  = aml->GetSym(hGTASA, "_ZN11CFileLoader13LoadPedObjectEPKc");
    uintptr_t symReqSpec  = aml->GetSym(hGTASA, "_ZN10CStreaming19RequestSpecialModelEiPKci");
    uintptr_t symReqModel = aml->GetSym(hGTASA, "_ZN10CStreaming12RequestModelEii");

    uintptr_t symFindItem = aml->GetSym(hGTASA, "_ZNK10CDirectory8FindItemEPKcRjS2_");
    if (!symFindItem) symFindItem = aml->GetSym(hGTASA, "_ZN10CDirectory8FindItemEPKcRjS2_");

    if (symLoadCd)   HOOK(LoadCdDirectory,     symLoadCd);
    if (symLoadPed)  HOOK(LoadPedObject,       symLoadPed);
    if (symReqSpec)  HOOK(RequestSpecialModel, symReqSpec);
    if (symFindItem) HOOK(DirectoryFindItem,   symFindItem);
    if (symReqModel) HOOK(RequestModel,        symReqModel);

    char status[256];
    snprintf(status, sizeof(status),
        "[HOOKS] LoadCd:%d LoadPed:%d ReqSpec:%d FindItem:%d ReqModel:%d ExtraDir:%d FileMgr:%d HudMsg:%d",
        symLoadCd != 0, symLoadPed != 0, symReqSpec != 0,
        symFindItem != 0, symReqModel != 0,
        ms_pExtraObjectsDir != nullptr, (FileMgr_OpenFile && FileMgr_Read && FileMgr_CloseFile),
        Hud_SetHelpMessage != nullptr);
    WriteLogRaw(status);
}
