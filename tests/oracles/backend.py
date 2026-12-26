"""Helpers for process timeout and native diagnostic stream tests."""
import json
import os
import subprocess
import time

def run_process(command, *, timeout=None, **options):
    """Preserve long deadlines without overflowing platform subprocess waits."""
    interval = 24 * 60 * 60
    if timeout is None or timeout <= interval:
        return subprocess.run(command, timeout=timeout, **options)

    input_data = options.pop('input', None)
    if input_data is not None:
        if options.get('stdin') is not None:
            raise ValueError('stdin and input arguments may not both be used')
        options['stdin'] = subprocess.PIPE
    if options.pop('capture_output', False):
        if options.get('stdout') is not None or options.get('stderr') is not None:
            raise ValueError('stdout and stderr cannot be combined with capture_output')
        options['stdout'] = subprocess.PIPE
        options['stderr'] = subprocess.PIPE
    check = options.pop('check', False)
    with subprocess.Popen(command, **options) as process:
        started = time.monotonic()
        try:
            while True:
                remaining = timeout - (time.monotonic() - started)
                try:
                    stdout, stderr = process.communicate(
                        input_data, timeout=max(0, min(remaining, interval)))
                    break
                except subprocess.TimeoutExpired as error:
                    if time.monotonic() - started >= timeout:
                        error.timeout = timeout
                        raise
                    # communicate retains buffered output and partially sent input.
                    input_data = None
        except subprocess.TimeoutExpired as error:
            process.kill()
            if os.name == 'nt':
                error.stdout, error.stderr = process.communicate()
            else:
                process.wait()
            raise
        except BaseException:
            process.kill()
            raise
        if check and process.returncode:
            raise subprocess.CalledProcessError(
                process.returncode, command, output=stdout, stderr=stderr)
        return subprocess.CompletedProcess(command, process.returncode, stdout, stderr)


def decode(stderr, successful, reports):
    if not stderr: return {'errors':[]}
    text=stderr.decode(errors='replace') if isinstance(stderr,bytes) else stderr
    try:
        packet=json.loads(text)
        if isinstance(packet,dict) and isinstance(packet.get('errors'),list): return packet
    except ValueError: pass
    errors=[]; information=''; cursor=0; scan=0; decoder=json.JSONDecoder()
    while scan<len(text):
        if text[scan]!='{': scan+=1; continue
        try: packet,end=decoder.raw_decode(text,scan)
        except ValueError: scan+=1; continue
        if isinstance(packet,dict) and isinstance(packet.get('errors'),list):
            information+=text[cursor:scan]; errors.extend(packet['errors']); scan=end; cursor=scan
        else: scan+=1
    if cursor or successful and reports:
        information+=text[cursor:]
        if not successful and not errors and information.strip():
            return {'errors':[{'type':'error','stage':'toolchain','pos':None,'msgs':[information.strip()]}]}
        return {'errors':errors,'information':information}
    return {'errors':[{'type':'warning' if successful else 'error','stage':'toolchain','pos':None,'msgs':[text.strip()]}]}
