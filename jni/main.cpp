#include <mod/amlmod.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <strings.h>
#include <cctype>
#include <cstdint>
#include <string>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <dirent.h>

MYMOD(net.aryan.pedredirect, PedRedirect, 1.6, Aryan)
NEEDGAME(com.rockstargames.gtasa)

// --- Settings (PedRedirect.ini) ---
static bool     g_EnableRedirect      = true;
static bool     g_EnableMissingLog    = true;
static bool     g_LogPedIdeID         = true;
static bool     g_EnableVBufGuard     = true;
static uint32_t g_MaxVBufKB           = 1900; // AA28/AA30 crash at ~1974 KB (2,022,160 bytes)
static bool     g_EnableDffValidate   = true;
static bool     g_EnableAutoBlacklist = true;

static std::string g_ConfigDir;
static std::string g_LogFilePath;
static std::string g_BadListPath;
static std::string g_DefaultFallback = "babu";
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
static std::unordered_set<std::string>              g_LoggedMissing;
static std::unordered_set<std::string>              g_BadModels;
static std::unordered_map<std::string, std::string> g_BadReasons;

// Active model tracking for live GPU guard
static std::string g_SpecialSlotToName[12]; // slots 1..10 -> model IDs 290..299
static std::string g_CurrSpecialOrig;
static std::string g_CurrSpecialTarget;
static std::string g_LastRequestedModel;
static std::string g_CurrRenderModel;

static int      g_InPedRender       = 0;
static int      g_InOpenGLInstance  = 0;
static bool     g_VBufOverflowHit   = false;
static uint32_t g_VBufOverflowBytes = 0;

// --- Engine Pointers ---
static void** ms_pExtraObjectsDir = nullptr;
static char*  StorageRootBuffer   = nullptr;
static void  (*Hud_SetHelpMessage)(const char*, uint16_t*, bool, bool, bool, uint32_t) = nullptr;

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

static bool IsSafeFallbackName(const std::string& name) {
    return name.empty() || name == g_DefaultFallback || name == "male01" || name == "player";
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
        FILE* f = fopen(g_BadListPath.c_str(), "a");
        if (f) {
            fprintf(f, "%s # %s\n", name.c_str(), reason.c_str());
            fflush(f);
            fclose(f);
        }
    }
}

// Follow chained redirects safely (e.g. cs_hern -> cshernandez -> aa10)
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
    // 0x10 = rwID_CLUMP
    if (rootHdr[0] != 0x10u) {
        outReason = "CORRUPT_HEADER";
        return false;
    }

    uint64_t clumpEnd = baseOff + 12ULL + (uint64_t)rootHdr[1];
    if (clumpEnd > endOff) clumpEnd = endOff;

    uint64_t pos = baseOff + 12ULL;
    int geomChecked = 0;

    while (pos + 12ULL <= clumpEnd) {
        if (fseek(fp, (long)pos, SEEK_SET) != 0) break;
        uint32_t ch[3] = {0, 0, 0};
        if (fread(ch, 4, 3, fp) != 3) break;
        uint32_t ctype = ch[0];
        uint32_t csize = ch[1];
        uint64_t nextPos = pos + 12ULL + (uint64_t)csize;

        // 0x1A = rwID_GEOMETRYLIST
        if (ctype == 0x1Au) {
            uint64_t gpos = pos + 12ULL;
            uint64_t gend = nextPos <= clumpEnd ? nextPos : clumpEnd;

            // Skip GeometryList Struct (0x01)
            if (gpos + 12ULL <= gend && fseek(fp, (long)gpos, SEEK_SET) == 0) {
                uint32_t sh[3] = {0, 0, 0};
                if (fread(sh, 4, 3, fp) == 3 && sh[0] == 0x01u) {
                    gpos += 12ULL + (uint64_t)sh[1];
                }
            }

            // Walk ALL Geometry (0x0F) chunks inside GeometryList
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
                        geomChecked++;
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

    (void)geomChecked;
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
                "EnableVBufGuard = 1\n"
                "MaxVBufKB = 1900\n"
                "EnableDffValidate = 1\n"
                "EnableAutoBlacklist = 1\n"
            );
            fclose(f);
        }
        return;
    }

    bool hasVBufKey = false;
    char buf[256];
    while (fgets(buf, sizeof(buf), f)) {
        std::string line = Trim(buf);
        if (line.empty() || line[0] == ';' || line[0] == '#' || line[0] == '[') continue;
        size_t eq = line.find('=');
        if (eq == std::string::npos) continue;

        std::string key = ToLower(Trim(line.substr(0, eq)));
        std::string val = Trim(line.substr(eq + 1));
        int num = atoi(val.c_str());

        if (key == "enableredirect")           g_EnableRedirect      = (num != 0);
        else if (key == "enablemissinglog")    g_EnableMissingLog    = (num != 0);
        else if (key == "logpedideid")         g_LogPedIdeID         = (num != 0);
        else if (key == "enablevbufguard")     { g_EnableVBufGuard = (num != 0); hasVBufKey = true; }
        else if (key == "maxvbufkb")           { if (num >= 512 && num <= 4096) g_MaxVBufKB = (uint32_t)num; hasVBufKey = true; }
        else if (key == "enabledffvalidate")   g_EnableDffValidate   = (num != 0);
        else if (key == "enableautoblacklist") g_EnableAutoBlacklist = (num != 0);
    }
    fclose(f);

    // Upgrade older v1.5 INI automatically by appending new v1.6 options
    if (!hasVBufKey) {
        FILE* fa = fopen(iniPath.c_str(), "a");
        if (fa) {
            fprintf(fa,
                "\n# PedRedirect v1.6 Crash-Guard Settings\n"
                "EnableVBufGuard = 1\n"
                "MaxVBufKB = 1900\n"
                "EnableDffValidate = 1\n"
                "EnableAutoBlacklist = 1\n"
            );
            fclose(fa);
        }
    }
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

static void LoadBadModelsList() {
    g_BadListPath = g_ConfigDir + "/bad_models.txt";
    FILE* f = fopen(g_BadListPath.c_str(), "r");
    if (!f) {
        f = fopen(g_BadListPath.c_str(), "w");
        if (f) {
            fprintf(f,
                "# Auto-generated by PedRedirect v1.6 Crash-Guard\n"
                "# Models listed here automatically fallback to default (e.g. wfybe)\n"
            );
            fclose(f);
        }
        return;
    }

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

// Helper: Resolve model name from a CPed* safely
static std::string GetModelNameFromPed(void* ped) {
    if (ped) {
        // CEntity::m_nModelIndex is at offset 0x22 on GTA SA ARM32
        uint16_t modelId = *(uint16_t*)((uintptr_t)ped + 0x22);
        if (modelId >= 290 && modelId <= 299) {
            int slot = (int)modelId - 289;
            if (!g_SpecialSlotToName[slot].empty()) return g_SpecialSlotToName[slot];
        }
        auto it = g_PedIdToInfo.find((int)modelId);
        if (it != g_PedIdToInfo.end()) {
            return it->second.finalName;
        }
    }
    return g_LastRequestedModel;
}

// Helper: Serve fallback ImgEntry (default -> male01)
static bool ServeFallbackDff(const std::string& origName, const std::string& logPrefix,
                             const std::string& hudReason, uint32_t& outOffset, uint32_t& outSize) {
    if (!g_DefaultFallback.empty()) {
        auto fb = g_ImgDffMap.find(g_DefaultFallback);
        if (fb != g_ImgDffMap.end()) {
            outOffset = fb->second.packedOffset;
            outSize   = fb->second.streamingSize;
            LogMissing("FB_" + origName, logPrefix + " -> Fallback loaded: " + g_DefaultFallback);
            ShowHudMsg(hudReason + ": " + origName + " -> " + g_DefaultFallback);
            return true;
        }
    }

    auto em = g_ImgDffMap.find("male01");
    if (em != g_ImgDffMap.end()) {
        outOffset = em->second.packedOffset;
        outSize   = em->second.streamingSize;
        LogMissing("FB_" + origName, logPrefix + " -> Default '" + g_DefaultFallback + "' missing! Loaded emergency: male01");
        ShowHudMsg(hudReason + ": " + origName + " -> male01");
        return true;
    }

    LogMissing("FB_" + origName, logPrefix + " -> Default '" + g_DefaultFallback + "' also missing!");
    ShowHudMsg(hudReason + ": " + origName + " (No fallback!)");
    return false;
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
                // Keep custom.img priority over cutscene.img / gta3.img
                if (existing != g_ImgDffMap.end() && existing->second.isCustom && !isCustomImg) {
                    continue;
                }

                // Validate custom.img DFF RenderWare headers (corrupt / >65535 verts)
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

    if (sscanf(line, " %d , %63[^, \t] , %63[^, \t] %n", &id, modelBuf, txdBuf, &consumed) >= 3 && id >= 0) {
        std::string origModel  = ToLower(modelBuf);
        std::string origTxd    = ToLower(txdBuf);
        std::string finalModel = ResolveRedirect(origModel);

        // If target is already blacklisted in bad_models.txt, redirect straight to default fallback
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

// --- HOOK 3: Special & Cutscene Characters Redirect (Chained + Auto-Blacklist Guard) ---
DECL_HOOKv(RequestSpecialModel, int slot, const char* name, int flags) {
    if (!name) {
        RequestSpecialModel(slot, name, flags);
        return;
    }

    std::string orig   = StripDff(name);
    std::string target = ResolveRedirect(orig);

    // If blacklisted/bad model -> redirect immediately to default fallback!
    if (IsBadModel(target) && !IsSafeFallbackName(target)) {
        std::string reason = g_BadReasons.count(target) ? g_BadReasons[target] : "UNSAFE";
        LogMissing("BAD_SP_" + target, "[BAD MODEL FALLBACK] Special " + orig + " -> " + target +
                   " (" + reason + ") -> Loaded: " + g_DefaultFallback);
        ShowHudMsg("Blocked: " + target + " -> " + g_DefaultFallback);
        target = g_DefaultFallback;
    } else if (target != orig) {
        WriteLogRaw("[REDIRECT SPECIAL] " + orig + " -> " + target);
    }

    if (slot >= 1 && slot <= 10) {
        g_SpecialSlotToName[slot] = target;
    }
    g_LastRequestedModel = target;

    g_CurrSpecialOrig   = orig;
    g_CurrSpecialTarget = target;

    RequestSpecialModel(slot, target.c_str(), flags);

    g_CurrSpecialOrig.clear();
    g_CurrSpecialTarget.clear();
}

// --- HOOK 4: Cutscene-Ready DirectoryFindItem (Redirect-First + Bad-Model Guard + Fallback) ---
DECL_HOOK(bool, DirectoryFindItem, void* self, const char* name, uint32_t& outOffset, uint32_t& outSize) {
    if (name && ms_pExtraObjectsDir && self == *ms_pExtraObjectsDir) {
        std::string lowName = ToLower(name);

        // Never touch .cut, .ifp, .txd, .dat files
        bool isNonDff = EndsWith(lowName, ".cut") || EndsWith(lowName, ".ifp") ||
                        EndsWith(lowName, ".txd") || EndsWith(lowName, ".dat");

        if (!isNonDff) {
            std::string cleanName = StripDff(lowName);
            std::string target    = ResolveRedirect(cleanName);

            // 0. If target is blacklisted/unsafe -> immediately serve safe fallback!
            if (IsBadModel(target) && !IsSafeFallbackName(target)) {
                std::string reason = g_BadReasons.count(target) ? g_BadReasons[target] : "UNSAFE";
                return ServeFallbackDff(
                    target,
                    "[BAD MODEL FALLBACK] " + cleanName + " -> " + target + " (" + reason + ")",
                    "Blocked",
                    outOffset, outSize
                );
            }

            g_LastRequestedModel = target;

            // 1. If redirected (even if original exists in cutscene.img), serve target first!
            if (target != cleanName) {
                auto it = g_ImgDffMap.find(target);
                if (it != g_ImgDffMap.end()) {
                    outOffset = it->second.packedOffset;
                    outSize   = it->second.streamingSize;
                    WriteLogRaw("[REDIRECT CUTSCENE] " + cleanName + " -> " + target);
                    return true;
                }
                std::string targetDff = target + ".dff";
                if (DirectoryFindItem(self, targetDff.c_str(), outOffset, outSize)) {
                    WriteLogRaw("[REDIRECT CUTSCENE] " + cleanName + " -> " + target);
                    return true;
                }
            }

            // 2. Try custom.img / indexed DFFs before vanilla cutscene.img
            auto itDirect = g_ImgDffMap.find(target);
            if (itDirect != g_ImgDffMap.end()) {
                outOffset = itDirect->second.packedOffset;
                outSize   = itDirect->second.streamingSize;
                return true;
            }

            // 3. Try original engine lookup
            if (DirectoryFindItem(self, name, outOffset, outSize)) {
                return true;
            }

            // 4. Missing -> Safe Fallback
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
DECL_HOOKv(RequestModel, int modelId, int flags) {
    if (!g_ImgDffMap.empty()) {
        auto it = g_PedIdToInfo.find(modelId);
        if (it != g_PedIdToInfo.end()) {
            const PedInfo& info = it->second;
            g_LastRequestedModel = info.finalName;

            bool isMissing = (g_ImgDffMap.find(info.finalName) == g_ImgDffMap.end());
            bool isBad     = IsBadModel(info.finalName) && !IsSafeFallbackName(info.finalName);

            if (isMissing || isBad) {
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

                int fallbackId = -1;
                auto fbIdIt = g_PedNameToId.find(g_DefaultFallback);
                if (fbIdIt != g_PedNameToId.end() && g_ImgDffMap.find(g_DefaultFallback) != g_ImgDffMap.end()) {
                    fallbackId = fbIdIt->second;
                    logLine += " -> Fallback ID: " + std::to_string(fallbackId) + " (" + g_DefaultFallback + ")";
                }

                LogMissing("PED_" + std::to_string(modelId), logLine);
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

// --- HOOK 6: CPed::Render (Track active ped model + skip already-blacklisted peds cleanly) ---
DECL_HOOKv(PedRender, void* ped) {
    std::string prevModel = g_CurrRenderModel;
    std::string pedModel  = GetModelNameFromPed(ped);

    if (g_EnableVBufGuard && IsBadModel(pedModel) && !IsSafeFallbackName(pedModel)) {
        return;
    }

    g_CurrRenderModel = pedModel;
    g_InPedRender++;
    PedRender(ped);
    g_InPedRender--;
    g_CurrRenderModel = prevModel;
}

// --- HOOK 7: _rxOpenGLInstance (Abort mesh instancing cleanly if VBuf overflow was blocked) ---
DECL_HOOK(void*, RxOpenGLInstance, void* object, void* instanceObject, void** repEntry,
          void* meshHeader, int instanceD3D9, void* callback) {
    g_InOpenGLInstance++;
    bool prevHit        = g_VBufOverflowHit;
    uint32_t prevBytes  = g_VBufOverflowBytes;
    g_VBufOverflowHit   = false;
    g_VBufOverflowBytes = 0;

    void* ret = RxOpenGLInstance(object, instanceObject, repEntry, meshHeader, instanceD3D9, callback);

    bool hitNow       = g_VBufOverflowHit;
    uint32_t hitBytes = g_VBufOverflowBytes;
    g_VBufOverflowHit   = prevHit;
    g_VBufOverflowBytes = prevBytes;
    g_InOpenGLInstance--;

    if (hitNow) {
        if (repEntry) *repEntry = nullptr;

        uint32_t kb = hitBytes / 1024u;
        std::string suspect = !g_CurrRenderModel.empty() ? g_CurrRenderModel : g_LastRequestedModel;
        std::string reason  = "VBUF_OVERFLOW:" + std::to_string(kb) + "KB";

        if (!suspect.empty() && !IsSafeFallbackName(suspect)) {
            AddBadModel(suspect, reason, true);
            LogMissing("VBUF_" + suspect,
                "[VBUF GUARD] Blocked crash on '" + suspect + "' (VBuf: " + std::to_string(kb) +
                " KB > Limit: " + std::to_string(g_MaxVBufKB) + " KB) -> Blacklisted to " + g_DefaultFallback);
            ShowHudMsg("Crash Blocked: " + suspect + " (" + std::to_string(kb) + "KB) -> " + g_DefaultFallback);
        } else {
            LogMissing("VBUF_UNK_" + std::to_string(kb),
                "[VBUF GUARD] Blocked heavy mesh crash (VBuf: " + std::to_string(kb) +
                " KB > Limit: " + std::to_string(g_MaxVBufKB) + " KB)");
            ShowHudMsg("Crash Blocked! Heavy mesh (" + std::to_string(kb) + "KB)");
        }
        return nullptr;
    }

    return ret;
}

// --- HOOK 8: RQVertexBuffer::Update (Stop SIGSEGV memcpy BEFORE RenderQueue overflows!) ---
DECL_HOOKv(RQVertexBufferUpdate, void* self, const void* data, unsigned int size) {
    if (g_EnableVBufGuard && g_InOpenGLInstance > 0) {
        uint32_t maxBytes = g_MaxVBufKB * 1024u;
        if (size > maxBytes) {
            g_VBufOverflowHit   = true;
            g_VBufOverflowBytes = (uint32_t)size;
            return; // Prevent SIGSEGV memcpy overflow!
        }
    }
    RQVertexBufferUpdate(self, data, size);
}

// --- Entry Point ---
extern "C" void OnModLoad() {
    g_ConfigDir   = aml->GetConfigPath();
    g_LogFilePath = g_ConfigDir + "/missing_models.log";

    LoadIniSettings();
    LoadRedirectList();
    LoadBadModelsList();

    if (g_EnableMissingLog) {
        FILE* f = fopen(g_LogFilePath.c_str(), "w");
        if (f) {
            fprintf(f, "=== PedRedirect v1.6 (Cutscene + GPU Crash-Guard) Log ===\n");
            fprintf(f, "Rules: %zu | Default: %s | Blacklisted: %zu | VBufGuard: %d (%u KB) | DffVal: %d\n",
                g_RedirectMap.size(), g_DefaultFallback.c_str(), g_BadModels.size(),
                g_EnableVBufGuard ? 1 : 0, g_MaxVBufKB, g_EnableDffValidate ? 1 : 0);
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

    uintptr_t symHud = aml->GetSym(hGTASA, "_ZN4CHud14SetHelpMessageEPKcPtbbbj");
    if (!symHud) symHud = aml->GetSym(hGTASA, "_ZN4CHud14SetHelpMessageEPKcPtbbb");
    SET_TO(Hud_SetHelpMessage, symHud);

    uintptr_t symLoadCd   = aml->GetSym(hGTASA, "_ZN10CStreaming15LoadCdDirectoryEPKci");
    uintptr_t symLoadPed  = aml->GetSym(hGTASA, "_ZN11CFileLoader13LoadPedObjectEPKc");
    uintptr_t symReqSpec  = aml->GetSym(hGTASA, "_ZN10CStreaming19RequestSpecialModelEiPKci");
    uintptr_t symReqModel = aml->GetSym(hGTASA, "_ZN10CStreaming12RequestModelEii");

    uintptr_t symFindItem = aml->GetSym(hGTASA, "_ZNK10CDirectory8FindItemEPKcRjS2_");
    if (!symFindItem) symFindItem = aml->GetSym(hGTASA, "_ZN10CDirectory8FindItemEPKcRjS2_");

    uintptr_t symPedRender = aml->GetSym(hGTASA, "_ZN4CPed6RenderEv");
    uintptr_t symOglInst   = aml->GetSym(hGTASA, "_Z17_rxOpenGLInstancePvS_PP10RwResEntryP12RpMeshHeaderiPFiS_P24RxOpenGLMeshInstanceDataiiE");
    uintptr_t symVBufUpd   = aml->GetSym(hGTASA, "_ZN14RQVertexBuffer6UpdateEPKvj");

    if (symLoadCd)   HOOK(LoadCdDirectory,     symLoadCd);
    if (symLoadPed)  HOOK(LoadPedObject,       symLoadPed);
    if (symReqSpec)  HOOK(RequestSpecialModel, symReqSpec);
    if (symFindItem) HOOK(DirectoryFindItem,   symFindItem);
    if (symReqModel) HOOK(RequestModel,        symReqModel);

    if (g_EnableVBufGuard) {
        if (symPedRender) HOOK(PedRender,            symPedRender);
        if (symOglInst)   HOOK(RxOpenGLInstance,     symOglInst);
        if (symVBufUpd)   HOOK(RQVertexBufferUpdate, symVBufUpd);
    }

    char status[320];
    snprintf(status, sizeof(status),
        "[HOOKS] LoadCd:%d LoadPed:%d ReqSpec:%d FindItem:%d ReqModel:%d PedRnd:%d OglInst:%d VBufUpd:%d ExtraDir:%d RootBuf:%d HudMsg:%d",
        symLoadCd != 0, symLoadPed != 0, symReqSpec != 0,
        symFindItem != 0, symReqModel != 0,
        symPedRender != 0, symOglInst != 0, symVBufUpd != 0,
        ms_pExtraObjectsDir != nullptr, StorageRootBuffer != nullptr,
        Hud_SetHelpMessage != nullptr);
    WriteLogRaw(status);
}
