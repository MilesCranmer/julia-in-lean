#!/usr/bin/env python3
"""Recheck registry theorems with Lean.jl, an independent Lean kernel written in Julia.

For each selected entry this exports the theorem and everything it depends on with
`lean4export`, then
  * checks that the export uses no axiom beyond Lean's three standard ones;
  * checks that the type of the theorem is the registered property (proven) or its negation (refuted);
  * lets Lean.jl check every exported declaration.

The library must be built, and `registry.tsv.metadata.jsonl` must be current:

    lake env lean scripts/coverage_metadata.lean > registry.tsv.metadata.jsonl
    python3 scripts/kernel_check.py --exporter lean4export --leanjl Lean.jl --julia julia Compiler/
"""

import argparse
import json
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
VERDICTS = {0: 'accepted', 1: 'REJECTED', 2: 'UNSUPPORTED', 3: 'INTERNAL ERROR'}


def read_export(path):
    """Return the axioms of an export, and the type expression of each theorem in it."""
    names, consts, apps, axioms, theorems = {0: ''}, {}, {}, set(), {}
    with path.open(encoding='utf-8') as lines:
        for line in lines:
            # Skip the other expressions unparsed: they are nearly all of the file.
            if not any(key in line for key in ('"in":', '"const":', '"app":', '"axiom":', '"thm":')):
                continue
            row = json.loads(line)
            if 'in' in row:
                part = row.get('str') or row['num']
                last = str(part['str'] if 'str' in row else part['i'])
                prefix = names[part['pre']]
                names[row['in']] = f'{prefix}.{last}' if prefix else last
            elif 'const' in row:
                consts[row['ie']] = names[row['const']['name']]
            elif 'app' in row:
                apps[row['ie']] = row['app']['fn'], row['app']['arg']
            elif 'axiom' in row:
                axioms.add(names[row['axiom']['name']])
            elif 'thm' in row:
                theorems[names[row['thm']['name']]] = row['thm']['type']
    return consts, apps, axioms, theorems


def statement_problems(entries, export):
    consts, apps, axioms, theorems = export
    problems = [f'axiom {name}' for name in sorted(axioms - AXIOMS)]
    for entry in entries:
        kind = theorems.get(entry['theorem'])
        if kind is None:
            problems.append(f"{entry['id']}: {entry['theorem']} is not an exported theorem")
            continue
        if entry['status'] == 'refuted':
            function, kind = apps.get(kind, (None, None))
            if consts.get(function) != 'Not':
                problems.append(f"{entry['id']}: the type of {entry['theorem']} is not a negation")
                continue
        if consts.get(kind) != entry['property']:
            problems.append(f"{entry['id']}: the type of {entry['theorem']} is not {entry['property']}")
    return problems


def check(args, source, entries, directory):
    start = time.monotonic()
    path = Path(directory) / (source.replace('/', '__') + '.ndjson')
    modules = sorted({entry['theorem_module'] for entry in entries})
    theorems = sorted({entry['theorem'] for entry in entries})
    with path.open('wb') as output:
        run = subprocess.run(['lake', 'env', args.exporter, *modules, '--', *theorems], stdout=output, stderr=subprocess.PIPE)
    if run.returncode:
        return source, len(entries), 'EXPORT FAILED', [run.stderr.decode('utf-8', 'replace').strip()], 0
    problems = statement_problems(entries, read_export(path))
    command = [args.julia, '--startup-file=no', f'--project={args.leanjl}', str(Path(args.leanjl) / 'bin' / 'check.jl'), str(path)]
    try:
        run = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=args.timeout)
        verdict = VERDICTS.get(run.returncode, f'EXIT {run.returncode}')
        if run.returncode:
            problems.append(run.stdout.decode('utf-8', 'replace').strip()[:2000])
    except subprocess.TimeoutExpired:
        verdict = 'TIMEOUT'
    if not args.keep:
        path.unlink()
    return source, len(entries), verdict, problems, time.monotonic() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('sources', nargs='*', help='prefixes of the Julia source files to check (default: all)')
    parser.add_argument('--exporter', required=True, help='lean4export executable built for this Lean version')
    parser.add_argument('--leanjl', required=True, help='checkout of https://github.com/tani/Lean.jl')
    parser.add_argument('--julia', default='julia', help='Julia executable that runs Lean.jl')
    parser.add_argument('--each', action='store_true', help='check each theorem on its own, to find a slow or rejected one')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--timeout', type=float, default=3600, help='seconds allowed for one Lean.jl run')
    parser.add_argument('--keep', type=Path, help='directory to keep the exports in')
    args = parser.parse_args()

    groups = defaultdict(list)
    with open('registry.tsv.metadata.jsonl', encoding='utf-8') as rows:
        for entry in map(json.loads, rows):
            if entry['theorem'] and (not args.sources or entry['julia_file'].startswith(tuple(args.sources))):
                groups[entry['julia_file'] + (f"@{entry['id']}" if args.each else '')].append(entry)
    if not groups:
        sys.exit('no settled entries match')

    failed = checked = 0
    with tempfile.TemporaryDirectory() as scratch, ThreadPoolExecutor(args.jobs) as pool:
        directory = args.keep or scratch
        for source, count, verdict, problems, seconds in pool.map(
                lambda item: check(args, *item, directory), sorted(groups.items())):
            good = verdict == 'accepted' and not problems
            checked += count if good else 0
            failed += 0 if good else count
            print(f'{"OK  " if good else "FAIL"} {source}: {count} theorems, {verdict}, {seconds:.0f}s', flush=True)
            for problem in problems:
                print(f'     {problem}', flush=True)
    print(f'KERNEL CHECK {checked} entries accepted, {failed} not')
    return int(bool(failed))


if __name__ == '__main__':
    sys.exit(main())
