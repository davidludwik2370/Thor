"""Compare generated diagnostics with live TLS edits, including original spans."""
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import queue
import subprocess
import tempfile
import time

from tests import test_tls as lsp
from tests.native_paths import file_uri_key
from tools.translation_gate import digest, fingerprint, require
from . import composition_run as baseline, compositions as gen


def units(text):
    return len(text.encode('utf-16-le')) // 2


def span(src, start, token):
    """Independent byte and UTF-16 coordinates, including CRLF and non-BMP text."""
    require(token and src.startswith(token, start) and '\n' not in token, f'bad anchor {token}')
    prefix = src[:start]
    offset = len(prefix.encode())
    line = prefix.count('\n') + 1
    col = units(prefix.rpartition('\n')[2]) + 1
    return dict(line=line, column=col, offset=offset, end_line=line,
                end_column=col+units(token), end_offset=offset+len(token.encode()))


def lsp_range(pos):
    return dict(start=dict(line=pos['line']-1, character=pos['column']-1),
                end=dict(line=pos['end_line']-1, character=pos['end_column']-1))


@dataclass(frozen=True)
class Edit:
    reason: str
    src: str
    site: dict
    primary: dict
    notes: tuple

    @property
    def repaired(self):
        return self.reason == 'repair'


def negative(case, reason, text, site, version):
    # Distinguish alias errors with the same wording on the same source line.
    # The original target columns refer to ASCII. Compute both coordinate
    # systems again after adding the Unicode prefix and changing line endings.
    marker = f'/* λ😀{" " * version} */ '
    rows = text.splitlines()
    i = site['line'] - 1
    line = rows[i]
    start = site['column'] - 1
    rows[i] = marker + line
    eol = '\r\n' if (version+case.seed) % 2 else '\n'
    src = ''.join(row+eol for row in rows)
    target = sum(len(row)+len(eol) for row in rows[:i])+len(marker)+start
    site = dict(site, column=site['column']+units(marker))
    owner = case.producer[0].owner
    callee = 'install' if case.config['guard'] == 'positive' else 'reject'
    token = {
        'missing-cleanup': case.producer[0].deferred[0], 'released-result': line[start:],
        'wrong-type': 'flag', 'out-of-scope': 'score', 'wrong-release': 'delete(row)',
        'alias-release': 'delete(alias)', 'moved-read': 'row', 'moved-alias': 'alias',
        'moved-view': 'view', 'view-transfer': f'{callee}(&slot, view, accept)',
        'discard-peer': '_', 'lost-peer': f'give_{case.seed}(flag)',
    }[reason]
    notes = []
    if reason == 'missing-cleanup':
        at = src.rindex('return')
        notes.append(('exit', span(src, at, src[at:].splitlines()[0])))
    if reason == 'released-result':
        cleanup = f'delete({owner})'
        allocation = f'fresh({case.bases["ab".index(owner)]})'
        notes.append(('cleanup', span(src, src.rindex(cleanup), cleanup)))
        notes.append(('originated', span(src, src.index(allocation), allocation)))
    if reason in ('moved-read', 'moved-alias', 'moved-view'):
        call = f'{callee}(&slot, {case.transfer}, accept)'
        notes.append(('transfer', span(src, src.index(call), call)))
    return Edit(reason, src, site, span(src, target, token), tuple(notes))


def edits(seed):
    case = gen.generate(seed)
    for v, (reason, text, site) in enumerate(baseline.controls(seed), 1):
        yield negative(case, reason, text, site, v)
    # An empty publish can come from the parser before the checker has run.
    # A unique compiler warning confirms that the corrected program was checked.
    marker = f'checked_edit_{seed}'
    entry = 'main :: proc() {'
    text = gen.source([case]).replace(entry, entry+'\n    if true { '+marker+' := 1 }')
    site = dict(code=None, message=f"'{marker}' declared but not used")
    yield Edit('repair', text, site, span(text, text.index(marker), marker), ())


def canonical(rows):
    return sorted(rows, key=fingerprint)


def from_cli(edit, rows):
    """Validate the complete compiler packet and translate only its coordinates."""
    expected = edit.site.get('slots', [edit.site['message']])
    require(len(rows) == len(expected), f'unexpected diagnostic count {rows}')
    found, converted = [], []
    for item in rows:
        require(item['pos'] == edit.primary and item.get('code') == edit.site['code'] and
                item['type'] == ('warning' if edit.repaired else 'error'),
                f'expected {edit.primary}, got {item}')
        message, = item['msgs']
        matches = [key for key in expected if key in message]
        require(len(matches) == 1, f'unexpected message {message}')
        found.extend(matches)
        related = []
        for note, (part, pos) in zip(item.get('related', []), edit.notes, strict=True):
            require(note['pos'] == pos and part in note['message'], f'bad related location {note}')
            related.append(dict(message=note['message'], range=lsp_range(pos)))
        converted.append(dict(message=message, severity=2 if edit.repaired else 1,
                              code=item.get('code', 'thor'), range=lsp_range(item['pos']),
                              related=related))
    require(Counter(found) == Counter(expected), 'missing or duplicate result diagnostic')
    return canonical(converted)


def check(edit, packet):
    cli = packet['cli']
    expected = dict(source=digest(edit.src.encode()), exit=0 if edit.repaired else 1,
                    cli=cli, tls=from_cli(edit, cli))
    require(fingerprint(packet) == fingerprint(expected), f'{edit.reason}: CLI/TLS disagreement: {packet}')


def cli_check(edit, compiler, path, env):
    work = path.parent
    path.write_bytes(edit.src.encode())
    result = subprocess.run([compiler, 'check', path, '--cache-dir', work/'cache', '--output-dir',
                             work/'out', '-thread-count:1', '-json-errors'], timeout=180, cwd=work,
                            env=env, text=True, capture_output=True)
    require(path.read_bytes() == edit.src.encode(), 'compiler changed source')
    require(result.returncode == (0 if edit.repaired else 1), result.stderr[:1200])
    data = json.loads(result.stderr)
    rows = data['errors']
    require(data['error_count'] == (0 if edit.repaired else len(rows)), 'wrong error count')
    for item in rows:
        for target in [item, *item.get('related', [])]:
            require(Path(target['pos'].pop('file')).resolve() == path, 'wrong diagnostic file')
    from_cli(edit, rows)
    return rows


def publication(client, uri, edit, timeout=60):
    # The server may publish parser results combined with the previous check
    # while checking the overlay. Wait for the distinct current primary.
    end = time.monotonic()+timeout
    last = []
    while time.monotonic() < end:
        try:
            msg = client.next(max(.01, end-time.monotonic()))
        except queue.Empty:
            break
        if msg.get('method') != 'textDocument/publishDiagnostics':
            continue
        params = msg['params']
        if file_uri_key(params['uri']) != file_uri_key(uri):
            continue
        last = params['diagnostics']
        if not any(d['range']['start'] == lsp_range(edit.primary)['start'] and
                   edit.site['message'] in d['message'] for d in last):
            continue
        out = []
        for d in last:
            related = []
            for note in d.get('relatedInformation', []):
                loc = note['location']
                require(file_uri_key(loc['uri']) == file_uri_key(uri), 'wrong related URI')
                related.append(dict(message=note['message'], range=loc['range']))
            out.append(dict(message=d['message'], severity=d['severity'], code=d['code'],
                            range=d['range'], related=related))
        return canonical(out)
    raise ValueError(f'{edit.reason}: missing current diagnostics, last publication {str(last)[:1200]}')


def compare(seed, compiler, env):
    with tempfile.TemporaryDirectory(prefix='thor-edit-') as tmp:
        root = Path(tmp).resolve()
        editor = root/'editor'
        editor.mkdir()
        path = editor/'main.thor'
        uri = path.as_uri()
        saved = b'package main\nmain :: proc() {}\n'
        path.write_bytes(saved)
        client = lsp.Client(editor, compiler_command=compiler)
        records = {}
        try:
            for version, edit in enumerate(edits(seed), 1):
                print(f'Checking diagnostics {seed}/{edit.reason}', flush=True)
                cli = cli_check(edit, compiler, root/path.name, env)
                doc = dict(uri=uri, version=version)
                if version == 1:
                    client.send('textDocument/didOpen', dict(textDocument=dict(doc, languageId='thor', text=edit.src)))
                else:
                    client.send('textDocument/didChange', dict(textDocument=doc, contentChanges=[dict(text=edit.src)]))
                tls = publication(client, uri, edit)
                require(path.read_bytes() == saved, 'unsaved edit changed disk source')
                packet = dict(source=digest(edit.src.encode()), exit=0 if edit.repaired else 1, cli=cli, tls=tls)
                check(edit, packet)
                records[edit.reason] = packet
        finally:
            client.close()
        return records
