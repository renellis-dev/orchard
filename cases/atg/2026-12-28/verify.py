"""Offline checks for the Orchard ATG proof package. Requires Python 3.10+."""
from __future__ import annotations
import argparse
from pathlib import Path, PurePosixPath
import hashlib, sys, subprocess, re, csv

ROOT = Path(__file__).resolve().parent
CHECKS = ('bounds', 'finite', 'pencils', 'star', 'mixed', 'collision', 'recovery', 'flags', 'height', 'onesided', 'path', 'broadcast', 'weighted', 'signed', 'positive', 'envelope', 'rates', 'wrect', 'replay_rates')
NAMES = ('transfer', 'square', 'sparse', 'grid', 'mixed', 'collision', 'stars', 'flags', 'height', 'onesided', 'frames', 'path', 'broadcast', 'weighted', 'signed', 'positive', 'rates', 'rectangular', 'book', 'overlap')
COUNT = 245
def require(truth, message):
    if not truth:
        raise SystemExit('FAILED | ' + message)
def read(name):
    return (ROOT / name).read_text(encoding='utf-8-sig')
def verify_manifest():
    seen = set()
    for line in read('SHA256SUMS.txt').splitlines():
        require(re.fullmatch(r'[0-9a-f]{64}  [^\r\n]+', line), 'malformed checksum line')
        digest, name = line.split('  ', 1)
        p = PurePosixPath(name)
        require(not p.is_absolute() and p.as_posix() == name and '..' not in p.parts
                and '\\' not in name and ':' not in name and name not in seen, 'invalid path ' + name)
        seen.add(name)
        path = ROOT / name
        require(path.is_file() and path.resolve() == path, 'file missing or linked ' + name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, 'digest mismatch ' + name)
    targets = {'check/orbits.json', 'check/rates-a.json', 'check/rates-w.json', 'check/rates-r.json', 'verify.py', 'lean/run.sh', 'lean/Check.lean', 'lean/Rate.lean', 'lean/Round.lean', 'lean/Projections.lean',
        'logs/lean-validation.txt', 'logs/python-validation.txt', 'sources.tsv',
        'volume.pdf', 'review.zh-CN.md', 'README.zh-CN.md', 'README.md', 'proof.zh-CN.md', 'spectral.zh-CN.md', 'lean/Book.lean', 'lean/FaceScale.lean'}
    targets |= {'check/' + s + '.py' for s in CHECKS}
    targets |= {s + '.md' for s in NAMES} | {'tex/' + s + '.tex' for s in NAMES}
    require(targets <= seen, 'required file missing from inventory')
    require(len(list(csv.DictReader(read('sources.tsv').splitlines(), delimiter='\t'))) == 53, 'source inventory')
    print('OK | SHA-256 for', len(seen), 'files. Source inventory has 53 PDF records.', flush=True)
    return seen
def inspect_log(seen):
    check = read('lean/Check.lean')
    imports = re.findall(r'^import (\w+)$', check, re.M)
    expected = re.findall(r'^#print axioms (\S+)$', check, re.M)
    declared = []
    for mod in imports:
        name = 'lean/' + mod + '.lean'
        require(name in seen, 'missing Lean module ' + name)
        text = read(name)
        require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b', text), 'review ' + mod)
        ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
        declared.extend(ns + '.' + s for s in re.findall(r'^(?:lemma|theorem) (\w+)', text, re.M))
    require(len(expected) == len(set(expected)) == COUNT and declared == expected, 'Lean list')
    log = read('logs/lean-validation.txt')
    require('Lean (version 4.19.0' in log and log.rstrip().endswith('Kernel checks completed.'), 'Lean version or end')
    require(not re.search(r'(?i)sorry|warning:|error:|failed', log), 'Lean diagnostics')
    require(re.findall(r'^Checking (\w+)$',log,re.M) == imports + ['Check'], 'Lean import order')
    lines = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log, re.M)
    require([s for s,_ in lines] == expected, 'incomplete dependency report')
    for name, axioms in lines:
        require(set(axioms.split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, 'axiom ' + name)
    print('OK | Existing Lean log and sources agree on', COUNT, 'declarations.')
    print('     This reads the recorded output. Run lean/run.sh in mathlib to recompile.',flush=True)
def run_tests():
    for name in CHECKS:
        proc = subprocess.run([sys.executable, '-E', '-B', '-S', '-X', 'utf8', name + '.py'],
            cwd=ROOT/'check', text=True, encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            print(proc.stdout)
            raise SystemExit(proc.returncode)
        require('passed' in proc.stdout, 'unexpected end ' + name)
        print('OK |',name+'.py',proc.stdout.strip().splitlines()[-1],flush=True)
if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--inventory-only', action='store_true', help='skip all executable finite checks')
    args = ap.parse_args()
    require(sys.version_info >= (3,10) and __debug__, 'use Python 3.10 or newer without -O')
    inspect_log(verify_manifest())
    if not args.inventory_only:
        run_tests()
    print('All requested offline checks passed.')
