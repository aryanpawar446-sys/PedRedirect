#include <mod/amlmod.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cctype>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>

MYMOD(net.aryan.pedredirect, PedRedirect, 1.0, Aryan)
NEEDGAME(com.rockstargames.gtasa)

// --- Settings (PedRedirect.ini) ---
static bool g_EnableRedirect   = true;
static bool g_EnableMissingLog = true;
static bool g_LogPedIdeID      = true;

static std::string g_ConfigDir;
static std::string g_LogFilePath;

// --- Data Maps ---
struct ImgEntry {
    uint32_t packedOffset;   // (offset & 0x00FFFFFF) | (archiveId << 24)
    uint16_t streamingSize;
};

struct PedInfo {
    std::string origName;
    std::string finalName;
};

static std::unordered_map<std::string, std::string> g_RedirectMap;   // orig -> replacement
static std::unordered_map<std::string, ImgEntry>    g_ImgDffMap;     // dff name (no ext) -> entry
static std::unordered_map<int, PedInfo>             g_PedIdToInfo;   // peds.ide ID -> names
static std::unordered_set<std::string>              g_LoggedMissing; // avoid duplicate spam

// Track active special model request for logging
static std::string g_CurrSpecialOrig;
static std::string g_CurrSpecialTarget;

// --- GTA SA Engine Pointers ---
static void** ms_pExtraObjectsDir = nullptr;
static unsigned int (*FileMgr_OpenFile)(const char*, const char*) = nullptr;
static int (*FileMgr_Read)(unsigned int, void*, int) = nullptr;
static int (*FileMgr_CloseFile)(unsigned int) = nullptr;

// --- Utility Functions ---
static std::string ToLower(std::string s) {
    for (char& c : s) c = (char)std::tolower((unsigned char)c);
    return s;
}

static std::string Trim(const std::string& s) {
    size_t start = 0;
    while (start < s.size() && std::isspace((unsigned char)s[start])) start++;
    size_t end = s.size();
    while (end > start && std::isspace((unsigned char)s[end - 1])) end--;
    return s.substr(start, end - start);
}

static void LogMissing(const std::string& key, const std::string& line) {
    if (!g_EnableMissingLog) return;
    if (g_LoggedMissing.find(key) != g_LoggedMissing.end()) return;
    g_LoggedMissing.insert(key);

    FILE* f = fopen(g_LogFilePath.c_str(), "a");
    if (f) {
        fprintf(f, "%s\n", line.c_str());
        fflush(f); // Crash/freeze-safe immediate write
        fclose(f);
    }
}

static void LoadIniSettings() {
    std::string iniPath = g_ConfigDir + "/PedRedirect.ini";
    FILE* f = fopen(iniPath.c_str(), "r");
    if (!f) {
        // Auto-create default INI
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
        // Auto-create sample txt
        f = fopen(txtPath.c_str(), "w");
        if (f) {
            fprintf(f,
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

        std::string orig = ToLower(Trim(line.substr(0, eq)));
        std::string repl = ToLower(Trim(line.substr(eq + 1)));
        if (!orig.empty() && !repl.empty()) {
            g_RedirectMap[orig] = repl;
        }
    }
    fclose(f);
}

// --- HOOK 1: Index all .dff files from every loaded .img (FLA-safe) ---
#pragma pack(push, 1)
struct RawImgHeader {
    char magic[4]; // "VER2"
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
    if (!filename || !FileMgr_OpenFile || !FileMgr_Read || !FileMgr_CloseFile) return;

    unsigned int fp = FileMgr_OpenFile(filename, "rb");
    if (!fp) return;

    RawImgHeader hdr;
    if (FileMgr_Read(fp, &hdr, sizeof(hdr)) == (int)sizeof(hdr) &&
        memcmp(hdr.magic, "VER2", 4) == 0 && hdr.count < 200000) {
        RawDirEntry ent;
        for (uint32_t i = 0; i < hdr.count; ++i) {
            if (FileMgr_Read(fp, &ent, sizeof(ent)) != (int)sizeof(ent)) break;
            ent.name[23] = '\0';
            std::string fname = ToLower(ent.name);
            size_t len = fname.size();
            if (len > 4 && fname.compare(len - 4, 4, ".dff") == 0) {
                std::string base = fname.substr(0, len - 4);
                ImgEntry ie;
                ie.packedOffset = (ent.offset & 0x00FFFFFFu) | (((uint32_t)archiveId & 0xFFu) << 24);
                ie.streamingSize = ent.streamingSize;
                g_ImgDffMap[base] = ie;
            }
        }
    }
    FileMgr_CloseFile(fp);
}

// --- HOOK 2: Regular Peds (peds.ide) Redirect + ID Mapping ---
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

    std::string orig = ToLower(name);
    std::string target = orig;

    if (g_EnableRedirect) {
        auto it = g_RedirectMap.find(orig);
        if (it != g_RedirectMap.end()) {
            target = it->second;
        }
    }

    g_CurrSpecialOrig   = orig;
    g_CurrSpecialTarget = target;

    RequestSpecialModel(slot, target.c_str(), flags);

    g_CurrSpecialOrig.clear();
    g_CurrSpecialTarget.clear();
}

// --- HOOK 4: Bridge Special -> Regular IMG lookup + Missing Special Log ---
DECL_HOOK(bool, DirectoryFindItem, void* self, const char* name, uint32_t& outOffset, uint32_t& outSize) {
    if (DirectoryFindItem(self, name, outOffset, outSize)) {
        return true;
    }

    // Only intercept ms_pExtraObjectsDir lookups
    if (name && ms_pExtraObjectsDir && self == *ms_pExtraObjectsDir) {
        std::string lowerName = ToLower(name);
        auto it = g_ImgDffMap.find(lowerName);
        if (it != g_ImgDffMap.end()) {
            outOffset = it->second.packedOffset;
            outSize   = it->second.streamingSize;
            return true;
        }

        // Not found in any loaded IMG -> Log immediately
        std::string logLine;
        if (!g_CurrSpecialOrig.empty() && g_CurrSpecialOrig != lowerName) {
            logLine = "[MISSING SPECIAL] Requested: " + g_CurrSpecialOrig +
                      " -> Redirected: " + lowerName + " (Not found in any IMG)";
        } else {
            logLine = "[MISSING SPECIAL] Requested: " + lowerName + " (Not found in any IMG)";
        }
        LogMissing("SP_" + lowerName, logLine);
    }
    return false;
}

// --- HOOK 5: Missing Regular Ped Log (peds.ide) ---
DECL_HOOKv(RequestModel, int modelId, int flags) {
    if (g_EnableMissingLog) {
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
                logLine += " (Not found in any IMG)";
                LogMissing("PED_" + std::to_string(modelId), logLine);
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

    // Fresh session header in log
    if (g_EnableMissingLog) {
        FILE* f = fopen(g_LogFilePath.c_str(), "w");
        if (f) {
            fprintf(f, "=== PedRedirect Missing Models Log ===\n");
            fflush(f);
            fclose(f);
        }
    }

    void* hGTASA = aml->GetLibHandle("libGTASA.so");
    if (!hGTASA) return;

    SET_TO(ms_pExtraObjectsDir, aml->GetSym(hGTASA, "_ZN10CStreaming19ms_pExtraObjectsDirE"));
    SET_TO(FileMgr_OpenFile,    aml->GetSym(hGTASA, "_ZN8CFileMgr8OpenFileEPKcS1_"));
    SET_TO(FileMgr_Read,        aml->GetSym(hGTASA, "_ZN8CFileMgr4ReadEjPvi"));
    SET_TO(FileMgr_CloseFile,   aml->GetSym(hGTASA, "_ZN8CFileMgr9CloseFileEj"));

    HOOKSYM(LoadCdDirectory,     hGTASA, "_ZN10CStreaming15LoadCdDirectoryEPKci");
    HOOKSYM(LoadPedObject,       hGTASA, "_ZN11CFileLoader13LoadPedObjectEPKc");
    HOOKSYM(RequestSpecialModel, hGTASA, "_ZN10CStreaming19RequestSpecialModelEiPKci");
    HOOKSYM(DirectoryFindItem,   hGTASA, "_ZNK10CDirectory8FindItemEPKcRjS2_");
    HOOKSYM(RequestModel,        hGTASA, "_ZN10CStreaming12RequestModelEii");
}
