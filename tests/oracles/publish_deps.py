"""Decoders for the synthetic publishing fixtures."""
import struct
from .publishing import PublishError

def macho(path):
    with path.open("rb") as stream:
        return stream.read(4) in {b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca", b"\xca\xfe\xba\xbf", b"\xbf\xba\xfe\xca"}


def pe_imports(path):
    """Read PE import and delay-import tables without requiring Visual Studio tools."""
    data = path.read_bytes()
    try:
        if data[:2] != b"MZ":
            raise ValueError("missing DOS header")
        pe = struct.unpack_from("<I", data, 0x3c)[0]
        if data[pe:pe + 4] != b"PE\0\0":
            raise ValueError("missing PE header")
        sections, optional_size = struct.unpack_from("<H12xH", data, pe + 6)
        optional = pe + 24
        magic = struct.unpack_from("<H", data, optional)[0]
        if magic not in (0x10b, 0x20b):
            raise ValueError("unsupported PE optional header")
        directories = optional + (96 if magic == 0x10b else 112)
        count = struct.unpack_from("<I", data, directories - 4)[0]
        image_base = struct.unpack_from("<I" if magic == 0x10b else "<Q", data, optional + (28 if magic == 0x10b else 24))[0]
        table = optional + optional_size
        section_data = [struct.unpack_from("<8sIIII", data, table + i * 40) for i in range(sections)]

        def offset(rva):
            for _, virtual_size, address, size, raw in section_data:
                if address <= rva < address + max(size, virtual_size):
                    position = raw + rva - address
                    if position >= len(data) or rva - address >= size:
                        break
                    return position
            raise ValueError("import address is outside file sections")

        def string(rva):
            start = offset(rva)
            end = data.index(b"\0", start)
            name = data[start:end].decode("ascii")
            if not name or "/" in name or "\\" in name or ":" in name:
                raise ValueError("invalid DLL import name")
            return name

        imports = []
        for index, width in [(1, 20), (13, 32)]:
            if count <= index:
                continue
            rva, size = struct.unpack_from("<II", data, directories + index * 8)
            if not rva:
                continue
            start = offset(rva)
            for position in range(start, min(len(data), start + size), width):
                record = data[position:position + width]
                if len(record) != width:
                    raise ValueError("truncated import table")
                if not any(record):
                    break
                if index == 1:
                    name = struct.unpack_from("<I", record, 12)[0]
                else:
                    attrs, name = struct.unpack_from("<II", record)
                    if not attrs & 1:
                        name -= image_base
                imports.append(string(name))
        return list(dict.fromkeys(imports))
    except (struct.error, ValueError, UnicodeError, IndexError) as exc:
        raise PublishError(f"Cannot inspect Windows executable {path.name}: {exc}") from exc


WINDOWS_SYSTEM = set("kernel32 user32 gdi32 gdi32full advapi32 shell32 ole32 oleaut32 uuid comdlg32 comctl32 ws2_32 winmm imm32 version shlwapi setupapi cfgmgr32 bcrypt crypt32 ncrypt secur32 iphlpapi dnsapi psapi dbghelp ntdll msvcrt ucrtbase opengl32 d3d11 d3d12 dxgi dwmapi shcore powrprof winhttp wininet hid winspool uxtheme normaliz msimg32 rpcrt4 avrt dinput8 dsound xinput1_4 xinput9_1_0 mfplat mfreadwrite mfuuid strmiids propsys wtsapi32 netapi32 userenv usp10 wintrust mswsock msasn1 kernelbase dcomp windowscodecs winusb win32u dhcpcsvc cryptbase profapi ktmw32 cabinet winbio winfax urlmon combase wldap32 activeds authz cryptui winhttp wininet winmm".split())
