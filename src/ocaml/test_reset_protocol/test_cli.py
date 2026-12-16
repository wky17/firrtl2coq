"""Exercise the real low generator's optional startup-reset boundary."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
fixture = '''FIRRTL version 1.2.0
circuit Tiny :
  module Tiny :
    input clock : Clock
    input reset : UInt<1>
    input data : UInt<1>
    output result : UInt<1>
    result <= data
    assert(clock, UInt<1>(1), UInt<1>(1), "") : check
'''
with tempfile.TemporaryDirectory(prefix='reset-cli-', dir=Path.cwd()) as work:
    work = Path(work)
    source = work / 'tiny.fir'
    source.write_text(fixture)
    def run(name, flags, success=True):
        target = work / (name + '.v')
        result = subprocess.run([str(binary), *flags, str(source), str(target)], capture_output=True, text=True)
        assert (result.returncode == 0) == success, (name, result.stderr)
        return target
    default = run('default', ['--formal']).read_bytes()
    # Captured from the unmodified generator for this exact fixture.
    expected = Path(__file__).with_name('default.sha256').read_text().strip()
    assert hashlib.sha256(default).hexdigest() == expected
    selected = run('selected', ['--formal', '--startup-reset', 'reset']).read_text()
    assert 'LoFormalResetProtocol.StartupReset' in selected
    assert 'LoFormalResetProtocol.run_circuit generated_lo_reset_policy' in selected
    assert 'lo_assume_' not in selected
    for name, flags in [
        ('nonformal', ['--startup-reset', 'reset']),
        ('missing', ['--formal', '--startup-reset', 'missing']),
        ('clock', ['--formal', '--startup-reset', 'clock']),
        ('output', ['--formal', '--startup-reset', 'result']),
        ('duplicate', ['--formal', '--startup-reset', 'reset', '--startup-reset', 'reset'])
    ]:
        run(name, flags, False)
print('PASS: default output unchanged, explicit policy emitted, invalid selections rejected')
