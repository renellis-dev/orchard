# SPDX-License-Identifier: MIT
"""Offline numerical checks for Orchard round 2. No fetch, solver or Lean build."""
import argparse
import csv
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

base = Path(__file__).resolve().parent
root = base.parents[1]
checks = base / "checks"
W = checks / "core"

def load(p):return json.loads(p.read_text(encoding='utf-8-sig'))
steps={
 'cube':['lih_cube_proof','lih_cube_controls','lih_cube_critical','lih_fold_verify','lih_tensorcheck'],
 'sweep':['lih15_verify --sweep'],
 'sample':['check_tables','limits','fleet_check --tables-only','check_regret','weekend_verify','weekend_stress'],
 'beh2':['kandala_check','kandala_cost','kandala_exact','kandala_product','kandala_box_check','kandala_common'],
 'lih':['lih_structure','lih_direct','lih_product_bound','lih_projection','lih_frontier','lih_rescue','lih_eleven','lih15_verify'],
 'environment':['eco_results','eco_matrix','eco_detail','eco_wind','eco_inverse','eco_wind_repeat','eco_delta','eco_rank'],
 'wetland':['yrd_verify','yrd_response','yrd_masks','yrd_overlap_check','yrd_pair_check','yrd_diametercheck','yrd_shiftcheck','yrd_regioncheck','yrd_pathcheck','yrd_gapcheck']}
def assertions(block):
 if block=='cube':
  d=load(R/'cube/witness76.json');assert (d['size'],d['edges'],d['pairs'])==(76,1678,10689)
  a=load(R/'cube/folds-checked.json')
  assert a['small']['checked']==9129 and a['full']['after']['2']['patterns']==131
  assert load(R/'lih/tensor-checked.json')['lower'][:3]==[17,257,4104]
 if block in ('sweep','lih'):
  q=load(R/'lih15/recomputed.json')
  assert [q['reps'],q['pairs'],q['leaves']]==[1260,56064,28013]
  if block=='sweep':assert q['full']
 if block=='sample':
  assert load(R/'feedback/V037-check.json')['score']==442926
  assert load(R/'feedback/V037-stress.json')['first_row_budget']==8
  assert load(R/'discovery/N097-regret-check.json')['False']['regret']==6
 if block=='beh2':
  z=load(R/'kandala/product.json')['all46_weighted_minus_best41_weighted']
  assert z['strictly_lower']==45 and z['strictly_higher']==19
  h=load(R/'kandala/menus.json');assert [len(h[k])for k in ['menus','variance46','envelope46']]==[23,6,4]
 if block=='lih':
  hits=load(R/'lih/eleven-check.json')['packing']
  assert sum(sum(i['gaps'].values())for i in hits.values())==264
  assert all(int(k)>=8 for i in hits.values()for k in i['gaps'])
  for k,rows in load(R/'lih/rescue.json').items():
   for entry in rows[:8]:
    a=entry['lost']
    for obs,_ in entry['maxima']:
     assert not sum(obs[4:]) and max(obs[:4])<=(2 if k=='H'else 1)
     assert sum(obs[:4])<=(8 if a>=6 else 4 if a>=4 else 0)
 if block=='environment':
  E=R/'environment'
  t=load(E/'results.json')['all']
  assert [t['auditable'],t['T']['hits'],t['G']['hits'],t['neither']['hits']]==[13,8,9,4]
  earlier=load(E/'late/sensitivity.json')
  ids={k for k,v in load(E/'labels.json').items()if v[1]}|{'P29','P30'}
  assert [sum(q[arm+'3']for q in earlier if q['id']in ids)for arm in 'TG']==[8,9]
  assert [sum(q[arm+'3']for q in earlier if q['id']in ids|{'P17'})for arm in 'TG']==[9,9]
  x=load(E/'wind-inverse.json')
  assert sum(v['passed']+v['reverse']for v in x['target'].values())==98
  assert load(E/'wind-repeat.json')['verification']['distinct']==496
  d=load(E/'delta-check.json')
  assert d['solutions']==160 and d['distinct']==24
  y=load(E/'rank-check.json')['discrete']
  assert [y['preserve'],y['pass_ev'],y['safe'],y['min_multiplier']]==[161,159,156,'3/2']
 if block=='wetland':
  t=load(R/'yrd/verified.json')
  assert t['maps'][1]['objective']==17657202268741646
  assert t['diameter']['10']['lower']==574 and t['diameter']['10']['upper']==591
  assert load(R/'yrd/loss-results.json')['caps']['cap-500']['max_only50']==1899
  q=load(R/'yrd/pair-results.json')
  assert 0.054229<=q['1982']['necessary']<q['1982']['sufficient']<=0.056731
  assert 0.074082<=q['2343']['necessary']<q['2343']['sufficient']<=0.079627
  z=load(R/'yrd/diameter/verified.json')
  assert [(z[h]['lower'],z[h]['upper'])for h in ('1','10','100')]==[(84,88),(574,591),(1870,1903)]
  v=load(R/'yrd/stability/region/verified.json')
  assert [len(v['regions']),v['contact']]==[3,'174723677/68898103128073']
  q=load(R/'yrd/stability/path/verified.json')
  assert len(q['steps'])==52 and q['nodes']==72439
  assert q['samples'][-2]['max_regret']==3021.6744988
  assert len(load(R/'yrd/stability/verified.json'))==6

def stage(blocks, scratch):
    # All generated reports and decompressed witnesses live outside the checkout.
    evidence = base / "evidence"
    for src in evidence.rglob("*"):
        if not src.is_file():
            continue
        path = src.relative_to(evidence)
        if path.parts[0] == "yrd" and "wetland" not in blocks:
            continue
        target = scratch / path
        target.parent.mkdir(parents=True, exist_ok=True)
        if src.suffix == ".gz":
            with gzip.open(src, "rb") as f, target.with_suffix("").open("wb") as g:
                shutil.copyfileobj(f, g)
        else:
            shutil.copyfile(src, target)
    diffusion = root / "diffusion" / "data"
    uptake = scratch / "uptake"
    uptake.mkdir()
    with (diffusion / "events.zh-CN.csv").open(encoding="utf-8-sig", newline="") as f:
        rows = list(csv.reader(f))[1:]
    (uptake / "events.json").write_text(json.dumps(rows), encoding="utf-8")
    for name in ("acqua-index.json", "release-clock.json", "release-terra.json"):
        shutil.copyfile(diffusion / "software" / name, uptake / name)


def execute(path, *args, expected=None):
    since = time.monotonic()
    print(f"  {path.relative_to(checks)}", end=" ", flush=True)
    result = subprocess.run(
        [sys.executable, "-ISB", "-X", "utf8", str(path), *args],
        cwd=R, env=dict(os.environ, ORCHARD_CHECK_DIR=str(R)),
        capture_output=True, encoding="utf-8", errors="replace",
    )
    if result.returncode:
        print(result.stdout[-1200:], result.stderr[-2048:], file=sys.stderr)
        raise SystemExit(result.returncode)
    if args and path.name == "yrd_gapcheck.py":
        print(result.stdout.strip())
    if expected is not None:
        assert json.loads(result.stdout) == load(expected), expected
    print(f"OK ({time.monotonic() - since:.2f}s)", flush=True)


def run(block, quick):
    print(f"[{block}]", flush=True)
    if block in steps:
        for item in steps[block]:
            name, *args = item.split()
            execute(W / (name + ".py"), *args)
        assertions(block)
    elif block == "sections":
        folder = checks / "sections"
        execute(folder / "verify_section.py", str(root / "cases/lih/lih_jw.json"),
                expected=folder / "logs/section.json")
    elif block == "load":
        folder = checks / "lih"
        if quick:
            execute(folder / "balance.py", "--quick")
        else:
            for name in ("balance", "full17", "count42"):
                execute(folder / (name + ".py"))
    elif block == "powers":
        for name in ("build", "verify", "pairs", "rate", "layers", "parity", "layers_bound", "tiny", "dual_cost"):
            execute(checks / "lih" / (name + ".py"))
    elif block == "classification":
        execute(checks / "classification/check.py", *(["--quick"] if quick else []))
    elif block == "sky":
        execute(checks / "sky/summary.py")
    else:
        raise ValueError(block)


def main():
    global R
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit("Use Python 3.10+ without -O.")
    available = [*steps, "load", "powers", "classification", "sections", "sky"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks", nargs="*", metavar="BLOCK", help=", ".join(available))
    parser.add_argument("--full", action="store_true", help="All Python checks except the optional sweep")
    parser.add_argument("--penalty", nargs=4, metavar=("TARGET", "L1", "L2", "L3"),
                        help="Check three effective penalty weights at target 50 or 60")
    args = parser.parse_args()
    if args.penalty:
        if args.blocks or args.full or args.penalty[0] not in {"50", "60"}:
            parser.error("Use --penalty 50|60 L1 L2 L3 alone.")
        with tempfile.TemporaryDirectory(prefix="orchard-penalty-") as tmp:
            R = Path(tmp)
            stage(["wetland"], R)
            execute(W / "yrd_gapcheck.py", *args.penalty)
        return
    if args.blocks and args.full:
        parser.error("Select blocks or --full.")
    if not set(args.blocks).issubset(available):
        parser.error("Choose from " + ", ".join(available))
    quick = not args.full and not args.blocks
    blocks = args.blocks or (["sample", "classification", "sections", "sky"] if quick
                             else [block for block in available if block != "sweep"])
    with tempfile.TemporaryDirectory(prefix="orchard-02-") as tmp:
        R = Path(tmp)
        stage(blocks, R)
        for block in blocks:
            run(block, quick)
    print("Passed:", ", ".join(blocks))


if __name__ == "__main__":
    main()
