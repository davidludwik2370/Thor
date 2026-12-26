"""Translate structured backend diagnostics and render one Thor diagnostic format."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys

from .sourcemap import Origin, position


def whole_word_span(raw, start, end):
    """Complete a copied word with a scan of its adjacent bytes only."""
    def word_byte(byte):
        return byte >= 128 or byte == ord('_') or chr(byte).isalnum()

    if not 0 <= start < len(raw) or not word_byte(raw[start]):
        return start, end
    first, last = start, start
    while first and word_byte(raw[first-1]):
        first -= 1
    while last < len(raw) and word_byte(raw[last]):
        last += 1
    text = raw[first:last].decode('utf-8', errors='replace')
    for match in re.finditer(r'\w+', text):
        low = first + len(text[:match.start()].encode())
        high = first + len(text[:match.end()].encode())
        if low <= start < high and end <= high:
            return low, high
    return start, end


def backend_error_flags(flags):
    """Leave room for native helper cascades before source-level deduplication.

    Odin counts repeated errors before merging them. Its small default budget
    can otherwise stop checking before an independent source error is visited.
    Explicit user limits retain their ordinary native meaning.
    """
    return [] if any(flag.startswith('-max-error-count:') for flag in flags) else ['-max-error-count:1000']


class Diagnostics:
    """Project point spans and restore expressions in synthetic packets."""
    def __init__(self, *, maps, generated):
        self.maps = maps
        self.generated = generated
        self.raw = {}
        self.prefixes = []
        self.expression_patterns = None

    def translate(self, errors):
        result = []
        for error in errors:
            pos = error['pos']
            point = self.maps[pos['file']].lookup(pos['offset'])
            start, end = point.start, point.end
            if point.exact:
                start, end = whole_word_span(self.raw[point.file], start, end)
            result.append(dict(error, pos=dict(pos, file=point.file, offset=start, end_offset=end)))
        return result

    def restore_expressions(self, messages):
        if self.expression_patterns is None:
            from .hygiene import tokens
            self.expression_patterns=[]
            for generated_file,mapping in self.maps.items():
                for a,b,source_file,start,end in sorted(mapping.expansions,key=lambda span:span[1]-span[0],reverse=True):
                    emitted=self.generated[generated_file][a:b]
                    original=self.raw[source_file][start:end].decode('utf-8')
                    text=emitted.decode('utf-8')
                    # Ordinary folded literals/type names need no cleanup.
                    # Replacing e.g. emitted '8' globally would corrupt 'i8'.
                    if not text or text==original or not any(prefix in text for prefix in self.prefixes):continue
                    # Odin pretty-prints expressions with its own whitespace.
                    # Match complete recorded token sequences, keeping literal
                    # contents and identifier boundaries intact.
                    pattern=None
                    if any(prefix in text for prefix in self.prefixes):
                        parts=[re.escape(token.decode('utf-8')) for _,_,token in tokens(emitted)]
                        if parts:pattern=re.compile(r'(?<!\w)'+r'\s*'.join(parts)+r'(?!\w)')
                    self.expression_patterns.append((text,pattern,original))
        for text,pattern,original in self.expression_patterns:
            messages=[message.replace(text,original) if text in message else
                      pattern.sub(lambda _:original,message) if pattern else message for message in messages]
        return messages
