"""Expected icon pixels and publish plan records for Rust protocol tests."""
from __future__ import annotations

from dataclasses import dataclass, field
import json
import os
from pathlib import Path, PurePosixPath, PureWindowsPath
import platform
import plistlib
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile

from .frontend import ThorError


class PublishError(ThorError):
    pass


def relative_path(value, description):
    if not isinstance(value, str) or not value or "\x00" in value:
        raise PublishError(f"{description} must be a nonempty relative path.")
    path = PurePosixPath(value.replace("\\", "/"))
    if path.is_absolute() or PureWindowsPath(value).drive or ".." in path.parts or path == PurePosixPath("."):
        raise PublishError(f"{description} must stay inside the project: {value!r}")
    return Path(*path.parts)


def validate_name(value, description="Application name"):
    if not isinstance(value, str) or not value.strip() or value in {".", ".."} \
            or any(c in value for c in '/\\<>:"|?*') or any(ord(c) < 32 for c in value) \
            or value.endswith((" ", ".")):
        raise PublishError(f"{description} must be a valid file name: {value!r}")
    if value.split(".", 1)[0].upper() in {"CON", "PRN", "AUX", "NUL", *[f"COM{i}" for i in range(1, 10)], *[f"LPT{i}" for i in range(1, 10)]}:
        raise PublishError(f"{description} is reserved on Windows: {value!r}")
    return value


def icon_image(path, *, warn=None):
    """Decode, crop transparent padding when possible, and bound icon resolution."""
    try:
        from PIL import Image
    except ImportError as exc:
        raise PublishError("Publishing PNG/ICO icons requires Pillow: python3 -m pip install Pillow") from exc
    if path.suffix.lower() not in {".png", ".ico"}:
        raise PublishError("Application icons must be PNG or ICO files.")
    try:
        with Image.open(path) as opened:
            expected = "PNG" if path.suffix.lower() == ".png" else "ICO"
            if opened.format != expected:
                raise ValueError(f"expected {expected} image data")
            image = opened.ico.getimage(max(opened.ico.sizes(), key=lambda s: s[0] * s[1])) if expected == "ICO" else opened
            image = image.convert("RGBA")
            width, height = image.size
            side = min(width, height)
            left, top = (width - side) // 2, (height - side) // 2
            visible = image.getchannel("A").getbbox()
            if visible is not None:
                # Shift a centered crop over transparent padding if doing so
                # can retain all visible pixels. RGB underneath alpha=0 does
                # not count as visible; even alpha=1 does.
                if visible[2] - visible[0] <= side:
                    left = min(max(left, visible[2] - side), visible[0])
                if visible[3] - visible[1] <= side:
                    top = min(max(top, visible[3] - side), visible[1])
            bounds = left, top, left + side, top + side
            cropped_visible = visible is not None and any((
                visible[0] < left, visible[1] < top,
                visible[2] > left + side, visible[3] > top + side))
            if width != height:
                image = image.crop(bounds)
            if side > 1024:
                image = image.resize((1024, 1024), Image.Resampling.LANCZOS)
            if cropped_visible and warn is not None:
                warn(f"Icon {path.name} was center-cropped from {width}x{height} to {side}x{side}; visible pixels were removed.")
            return image
    except (OSError, ValueError, SyntaxError, Image.DecompressionBombError) as exc:
        raise PublishError(f"Cannot read icon {path.name}: {exc}") from exc


def read_config(root):
    path = root / "thor.toml"
    if not path.exists():
        return {}
    try:
        try:
            import tomllib
        except ImportError:
            import tomli as tomllib
    except ImportError as exc:
        raise PublishError("Reading thor.toml needs Python 3.11+ or python3 -m pip install tomli.") from exc
    try:
        settings = tomllib.loads(path.read_text(encoding="utf-8")).get("publish", {})
    except (ValueError, OSError) as exc:
        raise PublishError(f"Cannot read thor.toml: {exc}") from exc
    if not isinstance(settings, dict):
        raise PublishError("thor.toml [publish] must be a table.")
    allowed = {"name", "id", "version", "icon", "resources", "libraries", "type"}
    unknown = settings.keys() - allowed
    if unknown:
        raise PublishError("Unknown [publish] setting: " + ", ".join(sorted(unknown)))
    for key in ("name", "id", "version", "icon", "type"):
        if key in settings and not isinstance(settings[key], str):
            raise PublishError(f"[publish].{key} must be a string.")
    for key in ("resources", "libraries"):
        if key in settings and (not isinstance(settings[key], list) or
                                any(not isinstance(x, str) or not x for x in settings[key])):
            raise PublishError(f"[publish].{key} must be an array of nonempty paths.")
    return settings


def collect_resources(root, entries):
    """Snapshot relative files, following only project-local, noncyclic links."""
    files = {}
    directories = set()

    def visit(path, relative, active):
        resolved = path.resolve()
        if not resolved.is_relative_to(root):
            raise PublishError(f"Resource symlink leaves the project: {relative}")
        if not path.exists():
            raise PublishError(f"Resource does not exist: {relative}")
        if path.is_dir():
            if resolved in active:
                raise PublishError(f"Resource directory contains a symlink cycle: {relative}")
            directories.add(relative)
            for child in sorted(path.iterdir()):
                visit(child, relative / child.name, active | {resolved})
        elif path.is_file():
            files[relative] = path
        else:
            raise PublishError(f"Resource is not an ordinary file or directory: {relative}")

    for value in entries:
        relative = relative_path(value, "Resource")
        visit(root / relative, relative, set())
    return files, directories


@dataclass
class Publisher:
    root: Path
    system: str
    arch: str
    name: str
    executable_name: str
    identifier: str
    version: str
    app_type: str
    output: Path
    icon: Path | None
    image: object
    resources: dict
    directories: set
    libraries: list
    linked_file: Path | None = None
    warnings: list[str] = field(default_factory=list)

    @classmethod
    def prepare(cls, entry, flags, options, *, system):
        root = entry.parent if entry.is_file() else entry
        if not root.is_dir():
            raise PublishError(f"Project does not exist: {root}")
        arch = 'arm64'
        target = next((f.split(":", 1)[1] for f in flags if f.startswith("-target:")), "")
        if target:
            parts = target.split("_")
            if len(parts) != 2 or parts[0] != system:
                raise PublishError("Publish on the target operating system; cross-OS publishing is not yet supported.")
            arch = parts[1]
        if any(f.startswith("-build-mode:") and f != "-build-mode:exe" for f in flags) or "-no-entry-point" in flags:
            raise PublishError("thor publish requires an executable build with an entry point.")
        if system == "windows" and any(f.startswith("-resource:") for f in flags):
            raise PublishError("thor publish manages Windows icon/version resources; custom -resource is not supported here.")
        config = read_config(root)
        explicit = next((f.split(":", 1)[1] for f in flags if f.startswith("-out:")), None)
        executable = Path(explicit).absolute() if explicit is not None else Path.cwd() / (Path.cwd().name or "program")
        executable_name = executable.name
        if system == "windows" and not executable_name.lower().endswith(".exe"):
            executable_name += ".exe"
        validate_name(executable_name, "Executable name")
        default_name = executable_name[:-4] if executable_name.lower().endswith(".exe") else executable_name
        name = validate_name(options.app_name if options.app_name is not None else config.get("name", default_name))
        identifier = options.app_id if options.app_id is not None else config.get("id", "local.thor." + (re.sub(r"[^a-z0-9-]+", "-", name.lower()).strip("-") or "app"))
        if not re.fullmatch(r"[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+", identifier):
            raise PublishError("Application ID must be a reverse-domain identifier such as com.example.myapp.")
        version = options.app_version if options.app_version is not None else config.get("version", "0.1.0")
        if not re.fullmatch(r"\d{1,5}(?:\.\d{1,5}){0,2}", version) or any(int(x) > 65535 for x in version.split(".")):
            raise PublishError("Application version must have one to three numeric components, each at most 65535.")
        app_type = options.app_type if options.app_type is not None else config.get("type", "gui")
        if app_type not in {"gui", "console"}:
            raise PublishError("Application type must be gui or console.")
        output_dir = (options.publish_dir or executable.parent).resolve()
        suffix = ".app" if system == "darwin" else f"-{system}-{arch}" + (".zip" if system == "windows" else ".tar.gz")
        output = output_dir / (name + suffix)
        selected = options.app_icon if options.app_icon is not None else config.get("icon")
        icon = None
        if selected is not None:
            icon = root / relative_path(str(selected), "Icon")
        else:
            candidates = [root / "assets" / ("icon" + ext) for ext in (".png", ".ico")]
            existing = [p for p in candidates if p.exists()]
            if len(existing) > 1:
                raise PublishError("Both assets/icon.png and assets/icon.ico exist; choose one with --app-icon or [publish].icon.")
            icon = existing[0] if existing else None
        if icon is not None and (not icon.is_file() or not icon.resolve().is_relative_to(root)):
            raise PublishError(f"Icon must be an existing file inside the project: {icon}")
        warnings = []
        image = icon_image(icon, warn=warnings.append) if icon is not None else None
        entries = [*config.get("resources", []), *options.app_resource]
        if (root / "assets").exists() or (root / "assets").is_symlink():
            if not (root / "assets").is_dir():
                raise PublishError("The automatic assets path must be a directory.")
            entries.insert(0, "assets")
        resources, directories = collect_resources(root, entries)
        if any(output.is_relative_to((root / path).resolve()) for path in directories):
            raise PublishError("Publish output must be outside the included resource directories.")
        if output in [p.resolve() for p in resources.values()] or output == root:
            raise PublishError("Publish output would replace a project input.")
        libraries = []
        for value in [*config.get("libraries", []), *options.app_library]:
            path = Path(value)
            path = (root / path).resolve() if not path.is_absolute() else path.resolve()
            if not path.exists() or not (path.is_file() or system == "darwin" and path.suffix == ".framework"):
                raise PublishError(f"Declared library does not exist or is unsupported: {value}")
            libraries.append(path)
        publisher = cls(root, system, arch, name, executable_name, identifier, version,
                        app_type, output, icon, image, resources, directories, libraries, warnings=warnings)
        publisher.check_output()
        return publisher

    def check_output(self):
        if self.output.is_symlink():
            raise PublishError("Publish output must not be a symlink.")
        if not self.output.exists():
            return
        try:
            if self.system == "darwin":
                data = json.loads((self.output / "Contents/Resources/thor-publish.json").read_text())
            elif self.system == "windows":
                with zipfile.ZipFile(self.output) as archive:
                    data = json.loads(archive.read(self.name + "/resources/thor-publish.json"))
            else:
                with tarfile.open(self.output) as archive:
                    data = json.load(archive.extractfile(self.name + "/resources/thor-publish.json"))
            if data.get("generator") != "thor" or data.get("schema") != 1:
                raise ValueError("not a Thor package")
        except (OSError, ValueError, KeyError, TypeError, tarfile.TarError, zipfile.BadZipFile) as exc:
            raise PublishError(f"Refusing to replace output not managed by thor publish: {self.output}") from exc

    def native_flags(self, flags, scratch):
        result = [f for f in flags if not f.startswith("-out:")]
        if not any(f.startswith('-o:') for f in result):
            result.append('-o:speed')
        exported = next((f.split(':', 1)[1] for f in result if f.startswith('-export-linked-libs-file:')), None)
        self.linked_file = Path(exported).absolute() if exported else scratch / 'linked-libraries.txt'
        if exported is None:
            result.append('-export-linked-libs-file:' + str(self.linked_file))
        if self.system == "darwin":
            extra = " ".join(f.split(":", 1)[1] for f in result if f.startswith("-extra-linker-flags:"))
            result = [f for f in result if not f.startswith("-extra-linker-flags:")]
            result.append("-extra-linker-flags:" + extra + " -Wl,-headerpad_max_install_names")
        elif self.system == "windows":
            expected = "windows" if self.app_type == "gui" else "console"
            specified = [f.split(":", 1)[1] for f in result if f.startswith("-subsystem:")]
            if specified and specified != [expected]:
                raise PublishError("-subsystem conflicts with --app-type; select gui or console with --app-type.")
            if not specified:
                result.append("-subsystem:" + expected)
            # The policy protocol compares argument paths. Icon contents
            # and package output have separate tests.
            result.append("-resource:" + str(scratch / "app.rc"))
        return result
