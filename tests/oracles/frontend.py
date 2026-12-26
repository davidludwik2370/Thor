"""Read the shared Odin parser's wire records for native frontend tests."""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


class ThorError(Exception):
    def __init__(self, message, *, diagnostics=None):
        super().__init__(message)
        self.diagnostics = diagnostics


def unquote(text: str) -> str:
    if text.startswith("`"):
        return text[1:-1]
    # Import/resource paths use Odin's quoted-string spelling. These common
    # escapes have the same spelling in JSON; reject unsupported spellings.
    try:
        return json.loads(text)
    except (ValueError, TypeError) as exc:
        raise ThorError(f"unsupported path literal: {text}") from exc


@dataclass(eq=False)
class Node:
    source: Source
    index: int
    data: dict
    children: list[Node] = field(default_factory=list)
    parent: Node | None = None

    @property
    def kind(self):
        return self.data["kind"]

    @property
    def start(self):
        return self.data["start"]

    @property
    def end(self):
        return self.data["end"]

    @property
    def text(self):
        return self.source.text(self.start, self.end)

    def role(self, name):
        index=self.data.get('role_nodes',{}).get(name)
        if index is not None:return self.source.nodes[index]
        return self.source.at(self.data.get("roles", {}).get(name), self)

    def group(self, name):
        return [self.source.at(s, self) for s in self.data.get("lists", {}).get(name, [])]

    def ancestors(self):
        current = self.parent
        while current:
            yield current
            current = current.parent



def frontend_binary(odin):
    executable = shutil.which(odin)
    if executable is None:
        raise ThorError(f"Odin compiler not found: {odin}; set THOR_ODIN or use --odin")
    version = subprocess.run([executable, "version"], capture_output=True, text=True, check=True).stdout
    digest = hashlib.sha256((str(Path(executable).resolve()) + version).encode())
    for path in sorted((ROOT / "frontend").rglob("*.odin")):
        digest.update(path.relative_to(ROOT).as_posix().encode())
        digest.update(path.read_bytes())
    directory = ROOT / ".thor-cache"
    directory.mkdir(exist_ok=True)
    suffix = ".exe" if os.name == "nt" else ""
    binary = directory / ("frontend-" + digest.hexdigest()[:20] + suffix)
    if not binary.exists():
        # A unique intermediate permits concurrent test/build processes.
        with tempfile.TemporaryDirectory(prefix="build-", dir=directory) as temporary:
            intermediate = Path(temporary) / ("frontend" + suffix)
            result = subprocess.run([executable, "build", str(ROOT / "frontend"), "-o:speed", f"-out:{intermediate}"])
            if result.returncode:
                raise ThorError("could not build Thor's Odin frontend")
            os.replace(intermediate, binary)
    return binary, executable



class Source:
    def __init__(self, path: Path, frontend: Path, *, thor=True, package=False, test=False, project_name="", raw=None, target=(), cache=True, cache_dir=None):
        self.path = path.resolve()
        self.thor = thor
        self.raw = path.read_bytes() if raw is None else raw
        self.cache_dir=cache_dir
        args = [str(frontend), str(path)] + ([] if thor else ["--odin"])
        if package:
            args.append("--package")
        if test:
            args.append("--test")
        args.append(f"--project-name={project_name}")
        if target:
            args.extend([f"--target-os={target[0]}", f"--target-arch={target[1]}"])
        args.append("--stdin")
        try:
            from . import parsecache
            result = parsecache.run(args,self.raw,enabled=cache,directory=cache_dir)
        except subprocess.TimeoutExpired as exc:
            raise ThorError(f"parser timed out: {path}") from exc
        if result.returncode:
            try:
                errors = json.loads(result.stdout)["errors"]
            except (ValueError, KeyError):
                errors = None
            raise ThorError(result.stderr.decode(errors="replace").strip() or f"parser failed: {path}", diagnostics=errors)
        try:
            self.info = json.loads(result.stdout)
        except ValueError as exc:
            raise ThorError(f"invalid frontend output for {path}") from exc
        self.nodes = [Node(self, i, d) for i, d in enumerate(self.info["nodes"])]
        for feature in self.info.get("features") or []:
            kinds={'Procedure'} if feature['kind']=='ComprehensionBody' else {'Call','Switch','Procedure'}
            node = next((n for n in self.nodes if n.start == feature["start"] and n.end == feature["end"] and n.kind in kinds), None)
            if node:
                if feature['kind']=='PureFunction':
                    node.data['pure']=True
                    continue
                node.data.update(feature)
                if feature['kind'] in {'Run','Runtime'}: node.data.setdefault('roles',{})['expr']=node.data['lists']['args'][0]
                if feature["kind"] in {"SwitchExpr", "CompileSwitchExpr", "CompileSwitch"}:
                    node.data.setdefault("roles", {})["selector"] = feature["selector"]
        # The AST command associates these independent parser tables
        # with the declaration or parameter at the matching byte offset.
        separators = {start: ends for start, *ends in self.info.get("declaration_separators") or []}
        immutable = {row[0] for row in self.info.get("immutables") or []}
        automatic = {row[0] for row in self.info.get("auto_parameters") or []}
        for node in self.nodes:
            if node.kind not in ("Field", "Declaration"):
                continue
            names = (node.data.get("lists") or {}).get("names")
            if node.kind == "Field":
                node.data["automatic"] = bool(names and names[0][0] in automatic)
            else:
                node.data["immutable"] = node.start in immutable
                first = names[0][0] if names else node.start
                if first in separators:
                    node.data["roles"]["separator"] = separators[first]
        self.excluded = self.info.get("excluded", False)
        self.diagnostics = self.info.get("diagnostics") or []
        if not self.nodes:
            self.nodes = [Node(self, 0, {"kind": "File", "start": 0, "end": len(self.raw), "parent": -1})]
        self.by_span: dict[tuple[int, int], list[Node]] = {}
        for n in self.nodes:
            self.by_span.setdefault((n.start, n.end), []).append(n)
            parent = n.data["parent"]
            if parent >= 0:
                n.parent = self.nodes[parent]
                n.parent.children.append(n)
        self.root = self.nodes[0]
        # Synthetic native scopes retain real expression nodes and their source
        # spans. Select expression roles explicitly rather than confusing them
        # with the zero/source-width wrapper statements around them.
        for feature in self.info.get('features') or []:
            if feature['kind']!='Comprehension':continue
            node=next(n for n in self.nodes if n.kind=='Comprehension' and n.start==feature['start'] and n.end==feature['end'])
            descendants=[n for n in self.nodes if node in n.ancestors()]
            loop=next(n for n in descendants if n.kind=='Range')
            loop.data['comprehension'] = node.index
            node.data['role_nodes']={'loop':loop.index,'expr':loop.role('expr').index}
            for role,key in [('type','container_type'),('output','output'),('key','key'),('cond','condition')]:
                span=feature[key]
                if span[0]<0:continue
                candidate=next(n for n in descendants if n.start==span[0] and n.end==span[1]
                    and n.kind not in {'Return','Block','If','Range','ComprehensionBody','ProcedureType','Fields'})
                node.data['role_nodes'][role]=candidate.index

    def import_dir(self, path):
        collection, suffix = path.split(":", 1)
        base = self.collections.get(collection)
        return (base / suffix).resolve() if base else None

    def text(self, start, end):
        return self.raw[start:end].decode("utf-8")

    def at(self, span, relative=None):
        if not span or span[0] < 0:
            return None
        candidates = self.by_span.get(tuple(span), [])
        if relative:
            for candidate in candidates:
                if candidate is not relative and relative in candidate.ancestors():
                    return candidate
        return next((n for n in candidates if n is not relative), None)
