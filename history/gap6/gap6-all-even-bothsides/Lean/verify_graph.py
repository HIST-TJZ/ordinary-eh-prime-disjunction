#!/usr/bin/env python3
"""Recompute transitive closures from the graph exported by Replay.lean."""
from pathlib import Path
import sys, hashlib

def verify_graph(path):
    path = Path(path)
    with path.open(encoding='utf-8') as src:
        head = next(src).rstrip('\n')
        if head != 'id\tkind\tmodule\tname\tdirect_dependencies':
            raise ValueError('Unexpected dependency header')
        rows, lookup = {}, {}
        for line in src:
            i, kind, module, name, raw = line.rstrip('\n').split('\t')
            key = int(i)
            if key in rows or name in lookup:
                raise ValueError('Duplicate node ' + name)
            edges = tuple(map(int, raw.split(','))) if raw else ()
            rows[key] = kind, module, name, edges
            lookup[name] = key
    project = {i for i, (_, m, _, _) in rows.items() if m == 'EHReflect' or m.startswith('EHReflect.')}
    expected = {'propext', 'Classical.choice', 'Quot.sound'}
    if not project:
        raise ValueError('No project roots')
    def closure(roots):
        stack = list(roots)
        seen = set()
        while stack:
            i = stack.pop()
            if i not in seen:
                seen.add(i)
                stack.extend(rows[i][3])
        names = {rows[i][2] for i in seen if rows[i][0] == 'axiom'}
        if not names <= expected:
            raise ValueError('Wrong axiom set: ' + repr(sorted(names)))
        return seen
    if closure(project) != set(rows):
        raise ValueError('Nodes not reachable from the project')
    for i in project:
        if rows[i][0] == 'axiom':
            raise ValueError('Project axiom ' + rows[i][2])
    targets = [
        'EHReflect.prime_disjunction', 'EHReflect.explicit_prime_disjunction',
        'EHReflect.explicit_central_pair', 'EHReflect.mangoldt_prime_disjunction',
        'EHReflect.mangoldt_central_pair', 'EHReflect.ordinary_iff_mangoldt',
        'StandardProblem.theta_gap_or_sums', 'StandardProblem.psi_gap_or_sums',
        'StandardProblem.theta_central', 'StandardProblem.psi_central',
        'StandardProblem.equivalence',
        'StandardProblem.theta_all_even_both', 'StandardProblem.psi_all_even_both', 'StandardProblem.fixed_all_even_both',
        'EHReflect.Resolution.fixed_resolution', 'EHReflect.Resolution.refutation',
        'EHReflect.Resolution.from_boards', 'EHReflect.Resolution.eventually_of_refutes',
        'EHReflect.Resolution.result_at_index', 'EHReflect.Resolution.fixed_result',
        'EHReflect.Resolution.fixed_theta', 'EHReflect.Resolution.fixed_psi',
    ]
    print('Graph nodes', len(rows), 'edges', sum(len(r[3]) for r in rows.values()),
          'project', len(project))
    for name in targets:
        i = lookup[name]
        if i not in project or rows[i][0] != 'theorem':
            raise ValueError('Missing project theorem ' + name)
        seen = closure([i])
        modules = {rows[j][1] for j in seen & project}
        if name.startswith('EHReflect.Resolution.') or name == 'StandardProblem.fixed_all_even_both':
            terms = {rows[j][2] for j in seen & project}
            # Check that no full-level result or assertion is invoked on this route.
            forbidden = {'EHReflect.OrdinaryEH','EHReflect.RealLevelEH','EHReflect.MangoldtEH',
                         'StandardProblem.PsiEH','StandardProblem.ThetaEH',
                         'EHReflect.prime_disjunction','EHReflect.eventually_good'}
            if name.rsplit('.',1)[1] in ('fixed_resolution','refutation'):
                forbidden.update({'EHReflect.EHAt','EHReflect.Bad','EHReflect.GapSix',
                                  'EHReflect.AdjacentGoldbach','EHReflect.Goldbach',
                                  'EHReflect.HasPair','StandardProblem.ThetaAt',
                                  'StandardProblem.PsiAt','StandardProblem.GapOrSums',
                                  'StandardProblem.CentralPair'})
            if forbidden & terms:
                raise ValueError('Unexpected dependency of '+name+': '+repr(forbidden & terms))
        print('TARGET', name, 'closure', len(seen), 'project', len(seen & project),
              'project_modules', len(modules))
    print('Graph axioms', ', '.join(sorted(expected)))
    print('Graph sha256', hashlib.sha256(path.read_bytes()).hexdigest())
    print('GRAPH PASS')

if __name__ == '__main__':
    verify_graph(sys.argv[1] if len(sys.argv) == 2 else 'dependencies.tsv')
