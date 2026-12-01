"""Builds the project, audits the axioms and replays every module in the kernel.

Usage:  python verify.py [--no-kernel]
"""
import os
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'\b(sorry|admit|native_decide|axiom|implemented_by|unsafe)\b')


def run(*cmd, **env):
    done = subprocess.run(cmd, cwd=root, capture_output=True, text=True, encoding='utf-8',
                          errors='replace', env=dict(os.environ, **env))
    if done.returncode:
        print((done.stdout + done.stderr)[-6000:])
        raise SystemExit('FAILED: ' + ' '.join(cmd))
    return done.stdout + done.stderr


sources = sorted((root / 'CriticalScaling').rglob('*.lean'))
for path in sources:
    code = re.sub(r'/-.*?-/|--[^\n]*', ' ', path.read_text(encoding='utf-8'), flags=re.S)
    found = FORBIDDEN.findall(code)
    # the only permitted `sorry` is the conjecture itself, in the statement file
    if found != (['sorry'] if path.name == 'Statement.lean' else []):
        raise SystemExit('%s contains %s' % (path.name, found))
modules = ['.'.join(p.relative_to(root).with_suffix('').parts) for p in sources]
# one module at a time, in dependency order: parallel builds exhaust memory on small machines
imports = {'.'.join(p.relative_to(root).with_suffix('').parts):
           re.findall(r'^import\s+(CriticalScaling\.\S+)', p.read_text(encoding='utf-8'), re.M)
           for p in sources}
order = []


def visit(name):
    if name not in order:
        for dep in imports[name]:
            visit(dep)
        order.append(name)


for name in modules:
    visit(name)
for number, name in enumerate(order, 1):
    run('lake', 'build', name)
    print('built %d/%d %s' % (number, len(order), name), flush=True)
run('lake', 'build')
print('build: ok (%d modules)' % len(modules))
audit = run('lake', 'env', 'lean', 'Audit.lean')
(root / 'audit.txt').write_text(audit, encoding='utf-8', newline='\n')
expected = re.findall(r'^#print axioms (\S+)', (root / 'Audit.lean').read_text(encoding='utf-8'), re.M)
reports = {n: {a.strip() for a in x.split(',') if a.strip()} for n, x in
           re.findall(r"'([^\s]+)' depends on axioms: \[(.*?)\]", audit, re.S)}
none = re.findall(r"'([^\s]+)' does not depend on any axioms", audit)
missing = [n for n in expected if n not in reports and n not in none]
bad = {n: sorted(a - ALLOWED) for n, a in reports.items() if a - ALLOWED}
if missing or bad:
    raise SystemExit('audit failed. missing: %s, unexpected axioms: %s' % (missing, bad))
print('audit: %d declarations, standard axioms only' % len(expected))
if '--no-kernel' not in sys.argv:
    for number, name in enumerate(modules, 1):
        run('lake', 'env', 'lean', 'KernelReplay.lean', REPLAY_MODULE=name)
        print('kernel %d/%d %s' % (number, len(modules), name), flush=True)
print('OK')
