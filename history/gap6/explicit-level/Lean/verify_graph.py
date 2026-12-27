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
        'EHReflect.Resolution.fixed_resolution', 'EHReflect.Resolution.refutation',
        'EHReflect.Resolution.from_boards', 'EHReflect.Resolution.eventually_of_refutes',
        'EHReflect.Resolution.result_at_index', 'EHReflect.Resolution.fixed_result',
        'EHReflect.Resolution.fixed_theta', 'EHReflect.Resolution.fixed_psi',
        'EHReflect.Resolution.RanksBudget.pay',
        'EHReflect.Resolution.Certificate.refutes',
        'EHReflect.Resolution.explicit_ranks',
        'EHReflect.Resolution.formula_refutes',
        'EHReflect.Resolution.explicit_refutation',
        'EHReflect.Resolution.thresholdAt_result',
        'EHReflect.Resolution.calculated_result',
        'EHReflect.Resolution.calculated_theta',
        'EHReflect.Resolution.calculated_psi',
        'EHReflect.Resolution.calculated_formula',
        'EHReflect.Resolution.Tower.Front.certificate',
        'EHReflect.Resolution.Tower.Front.resolves',
        'EHReflect.Resolution.Tower.Front.sufficientLevel',
        'EHReflect.Resolution.Tower.tower_result',
        'EHReflect.Resolution.Tower.tower_claim',
        'EHReflect.Resolution.Tower.tower_theta',
        'EHReflect.Resolution.Tower.tower_psi',
        'EHReflect.Resolution.Tilt.exponential',
        'EHReflect.Resolution.Tilt.retained',
        'EHReflect.Resolution.Tilt.obstruction',
        'EHReflect.Resolution.Tilt.Size.refutation',
        'EHReflect.Resolution.Tilt.Size.level',
        'EHReflect.Resolution.Tilt.Size.sufficient',
        'EHReflect.Resolution.Tilt.triple_result',
        'EHReflect.Resolution.Tilt.triple_theta',
        'EHReflect.Resolution.Tilt.triple_psi',
        'EHReflect.Arithmetic.flip_rank_upper',
        'EHReflect.Resolution.Opposite.otherFromBoards',
        'EHReflect.Resolution.Opposite.oppositeMoment',
        'EHReflect.Resolution.Opposite.payThird',
        'EHReflect.Resolution.Opposite.payPlain',
        'EHReflect.Resolution.Opposite.budget',
        'EHReflect.Resolution.Opposite.lowPaid',
        'EHReflect.Resolution.Opposite.fromGenuine',
        'EHReflect.Resolution.Opposite.thresholdResult',
        'EHReflect.Resolution.Opposite.refutation',
        'EHReflect.Resolution.Opposite.reached',
        'EHReflect.Resolution.Opposite.sufficient',
        'EHReflect.Resolution.Opposite.double_result',
        'EHReflect.Resolution.Opposite.double_theta',
        'EHReflect.Resolution.Opposite.double_psi',
        'EHReflect.Resolution.Geo.probeComparison',
        'EHReflect.Resolution.Geo.scaledMass',
        'EHReflect.Resolution.Geo.evenProbe',
        'EHReflect.Resolution.Geo.patchBound',
        'EHReflect.Resolution.Geo.fee',
        'EHReflect.Resolution.Geo.Choice.rank',
        'EHReflect.Resolution.Geo.retained',
        'EHReflect.Resolution.Geo.obstruction',
        'EHReflect.Resolution.Geo.Choice.lowPaid',
        'EHReflect.Resolution.Geo.Choice.impossible',
        'EHReflect.Resolution.Geo.Choice.reached',
        'EHReflect.Resolution.Geo.Choice.sufficient',
        'EHReflect.Resolution.Geo.polynomial_result',
        'EHReflect.Resolution.Geo.polynomial_theta',
        'EHReflect.Resolution.Geo.polynomial_psi',
        'EHReflect.Resolution.Speed.oddExact',
        'EHReflect.Resolution.Speed.fineThird',
        'EHReflect.Resolution.Speed.fourthUpper',
        'EHReflect.Resolution.Speed.sumThird',
        'EHReflect.Resolution.Speed.payPlain',
        'EHReflect.Resolution.Speed.upPlain',
        'EHReflect.Resolution.Speed.probeStrong',
        'EHReflect.Resolution.Speed.patchBound',
        'EHReflect.Resolution.Speed.Params.fee',
        'EHReflect.Resolution.Speed.Params.transfer',
        'EHReflect.Resolution.Speed.Params.lowPaid',
        'EHReflect.Resolution.Speed.Params.impossible',
        'EHReflect.Resolution.Speed.Params.reached',
        'EHReflect.Resolution.Speed.Params.sufficient',
        'EHReflect.Resolution.Speed.fourth_result',
        'EHReflect.Resolution.Speed.fourth_theta',
        'EHReflect.Resolution.Speed.fourth_psi',
        'EHReflect.Resolution.Mirror.symOdd',
        'EHReflect.Resolution.Mirror.signed',
        'EHReflect.Resolution.Mirror.move',
        'EHReflect.Resolution.Mirror.interleave',
        'EHReflect.Resolution.Mirror.compare',
        'EHReflect.Resolution.Mirror.translated',
        'EHReflect.Resolution.Mirror.displacedCount',
        'EHReflect.Resolution.Mirror.allShifts',
        'EHReflect.Resolution.Mirror.shiftRow',
        'EHReflect.Resolution.Mirror.genuineTail',
        'EHReflect.Resolution.Mirror.retainedBound',
        'EHReflect.Resolution.Mirror.lowPaid',
        'EHReflect.Resolution.Mirror.keep',
        'EHReflect.Resolution.Mirror.conflict',
        'EHReflect.Resolution.Mirror.actual',
        'EHReflect.Resolution.Mirror.reached',
        'EHReflect.Resolution.Mirror.sufficient',
        'EHReflect.Resolution.Mirror.mirror_result',
        'EHReflect.Resolution.Mirror.mirror_theta',
        'EHReflect.Resolution.Mirror.mirror_psi',
        'EHReflect.Resolution.SizedLimit.marked',
        'EHReflect.Resolution.SizedLimit.square',
        'EHReflect.Resolution.SizedLimit.paired_bound',
        'EHReflect.Resolution.SizedLimit.guardEventually',
        'EHReflect.Resolution.SizedLimit.rank_upper_at_level',
        'EHReflect.Resolution.SizedLimit.projection',
        'EHReflect.Resolution.SizedLimit.approxTwo',
        'EHReflect.Resolution.SizedLimit.income',
        'EHReflect.Resolution.SizedLimit.total',
        'EHReflect.Resolution.SizedLimit.pairEstimate',
        'EHReflect.Resolution.SizedLimit.tailPaid',
        'EHReflect.Resolution.SizedLimit.singletonCharge',
        'EHReflect.Resolution.SizedLimit.conflict',
        'EHReflect.Resolution.SizedLimit.actual',
        'EHReflect.Resolution.SizedLimit.reached',
        'EHReflect.Resolution.SizedLimit.sufficient',
        'EHReflect.Resolution.SizedLimit.uniform_result',
        'EHReflect.Resolution.SizedLimit.uniform_theta',
        'EHReflect.Resolution.SizedLimit.uniform_psi',
        'EHReflect.Resolution.Fifth.mean',
        'EHReflect.Resolution.Fifth.rank',
        'EHReflect.Resolution.Fifth.point',
        'EHReflect.Resolution.Fifth.interpolate',
        'EHReflect.Resolution.Fifth.firstBudget_bound',
        'EHReflect.Resolution.Fifth.massBudget_bound',
        'EHReflect.Resolution.Fifth.room',
        'EHReflect.Resolution.Fifth.bill',
        'EHReflect.Resolution.Fifth.block',
        'EHReflect.Resolution.Fifth.bands',
        'EHReflect.Resolution.Fifth.paid',
        'EHReflect.Resolution.Fifth.payment',
        'EHReflect.Resolution.Fifth.upper',
        'EHReflect.Resolution.Fifth.conflict',
        'EHReflect.Resolution.Fifth.actual',
        'EHReflect.Resolution.Fifth.reached',
        'EHReflect.Resolution.Fifth.sufficient',
        'EHReflect.Resolution.Fifth.singleton_result',
        'EHReflect.Resolution.Fifth.singleton_theta',
        'EHReflect.Resolution.Fifth.singleton_psi',
    ]
    print('Graph nodes', len(rows), 'edges', sum(len(r[3]) for r in rows.values()),
          'project', len(project))
    for name in targets:
        i = lookup[name]
        if i not in project or rows[i][0] != 'theorem':
            raise ValueError('Missing project theorem ' + name)
        seen = closure([i])
        modules = {rows[j][1] for j in seen & project}
        if name.startswith('EHReflect.Resolution.'):
            terms = {rows[j][2] for j in seen & project}
            # Check that no full-level result or assertion is invoked on this route.
            forbidden = {'EHReflect.OrdinaryEH','EHReflect.RealLevelEH','EHReflect.MangoldtEH',
                         'StandardProblem.PsiEH','StandardProblem.ThetaEH',
                         'EHReflect.prime_disjunction','EHReflect.eventually_good'}
            if name.rsplit('.',1)[1] in ('fixed_resolution','refutation','pay','refutes','explicit_ranks','formula_refutes','explicit_refutation','certificate','obstruction','retained','exponential','oppositeMoment','payThird','payPlain','budget','lowPaid','probeComparison','scaledMass','evenProbe','patchBound','fee','rank','impossible'):
                forbidden.update({'EHReflect.EHAt','EHReflect.Bad','EHReflect.GapSix',
                                  'EHReflect.AdjacentGoldbach','EHReflect.Goldbach',
                                  'EHReflect.HasPair','StandardProblem.ThetaAt',
                                  'StandardProblem.PsiAt','StandardProblem.GapOrSums',
                                  'StandardProblem.CentralPair'})
            if name in targets[19:]:
                forbidden.update({'EHReflect.Resolution.'+x for x in (
                    'fixed_resolution','cutoff','cutoff_refutes','refutation',
                    'constants','index','exponent','fixed_result','fixed_theta','fixed_psi',
                    'result_at_index','costs_exist','obstruction')})
            if name in targets[29:]:
                forbidden.update({'EHReflect.Resolution.'+x for x in (
                    'explicitIndex','explicitThreshold','formula_refutes',
                    'explicit_refutation','calculated_result')})
            if name in targets[36:]:
                forbidden.update(["StandardProblem.towerLevel","EHReflect.Resolution.Tower.tower_result","EHReflect.Resolution.Tower.Front.resolves","EHReflect.Resolution.Tower.Front.certificate"])
            if name in targets[45:]:
                forbidden.update(["StandardProblem.tripleLevel","EHReflect.Resolution.Tilt.triple_result","EHReflect.Resolution.Tilt.Size.refutation","EHReflect.Resolution.Tilt.Size.level"])
            if name in targets[60:]:
                forbidden.update(["StandardProblem.doubleLevel","EHReflect.Resolution.Opposite.double_result","EHReflect.Resolution.Opposite.refutation","EHReflect.Resolution.Opposite.reached","EHReflect.Resolution.Opposite.sufficient"])
            if name in targets[75:]:
                forbidden.update(["StandardProblem.polynomialLevel","EHReflect.Resolution.Geo.polynomial_result","EHReflect.Resolution.Geo.Choice.impossible","EHReflect.Resolution.Geo.Choice.reached","EHReflect.Resolution.Geo.Choice.sufficient"])
            if name in targets[92:]:
                forbidden.update(["StandardProblem.fourthLevel","EHReflect.Resolution.Speed.fourth_result","EHReflect.Resolution.Speed.Params.impossible","EHReflect.Resolution.Speed.Params.reached","EHReflect.Resolution.Speed.Params.sufficient"])
            if name in targets[112:]:
                forbidden.update(["StandardProblem.mirrorLevel","EHReflect.Resolution.Mirror.mirror_result","EHReflect.Resolution.Mirror.actual","EHReflect.Resolution.Mirror.reached","EHReflect.Resolution.Mirror.sufficient","EHReflect.Resolution.Mirror.conflict"])
            if name in targets[131:]:
                forbidden.update(["StandardProblem.uniformLevel","EHReflect.Resolution.SizedLimit.uniform_result","EHReflect.Resolution.SizedLimit.actual","EHReflect.Resolution.SizedLimit.reached","EHReflect.Resolution.SizedLimit.sufficient","EHReflect.Resolution.SizedLimit.conflict","EHReflect.Resolution.SizedLimit.singletonCharge","EHReflect.Resolution.Mirror.retainedBound","EHReflect.Four.charge_bound"])
            if forbidden & terms:
                raise ValueError('Unexpected dependency of '+name+': '+repr(forbidden & terms))
        print('TARGET', name, 'closure', len(seen), 'project', len(seen & project),
              'project_modules', len(modules))
    idx=lookup['EHReflect.Resolution.explicitIndex']
    names={rows[i][2] for i in closure([idx])}
    reject={'Nat.Prime','Real.exp','Real.log','EHReflect.EHAt',
            'EHReflect.Resolution.explicitCosts','EHReflect.Resolution.constants',
            'EHReflect.Resolution.anchor','EHReflect.Resolution.fixed_resolution',
            'EHReflect.Resolution.cutoff','EHReflect.Resolution.index',
            'EHReflect.Resolution.Evidence','StandardProblem.GapOrSums'}
    if names & reject:
        raise ValueError('Unexpected index ancestor: '+repr(names & reject))
    # Real.floorRing is constructed through existence of a least integer.
    # Prove that no path to Nat.find bypasses that one mathlib instance.
    seen, stack = set(), [idx]
    while stack:
        i=stack.pop()
        if i in seen or rows[i][2]=='Real.instFloorRing':
            continue
        seen.add(i)
        stack.extend(rows[i][3])
    if 'Nat.find' in {rows[i][2] for i in seen}:
        raise ValueError('Nat.find outside the mathlib floor instance')
    print('Explicit index checked',len(names),'nodes, no Nat.find outside Real.instFloorRing')
    tower = closure([lookup['StandardProblem.towerLevel']])
    tnames = {rows[i][2] for i in tower}
    if tnames & (reject | {'Nat.find', 'Real.instFloorRing', 'Nat.log',
                           'EHReflect.Resolution.numericRates'}):
        raise ValueError('Unexpected tower ancestor')
    if {rows[i][2] for i in tower & project} != {'StandardProblem.towerLevel'}:
        raise ValueError('External project definitions in the tower')
    print('Tower checked', len(tower), 'nodes and one standalone project definition')
    tower = closure([lookup['StandardProblem.tripleLevel']])
    tnames = {rows[i][2] for i in tower}
    if tnames & (reject | {'Nat.find', 'Real.instFloorRing', 'Nat.log',
                           'EHReflect.Resolution.numericRates'}):
        raise ValueError('Unexpected tower ancestor')
    if {rows[i][2] for i in tower & project} != {'StandardProblem.tripleLevel'}:
        raise ValueError('External project definitions in the tower')
    print('tripleLevel checked', len(tower), 'nodes and one standalone project definition')
    tower = closure([lookup['StandardProblem.doubleLevel']])
    tnames = {rows[i][2] for i in tower}
    if tnames & (reject | {'Nat.find', 'Real.instFloorRing', 'Nat.log',
                           'EHReflect.Resolution.numericRates'}):
        raise ValueError('Unexpected tower ancestor')
    if {rows[i][2] for i in tower & project} != {'StandardProblem.doubleLevel'}:
        raise ValueError('External project definitions in the tower')
    print('doubleLevel checked', len(tower), 'nodes and one standalone project definition')
    tower = closure([lookup['StandardProblem.polynomialLevel']])
    tnames = {rows[i][2] for i in tower}
    if tnames & (reject | {'Nat.find', 'Real.instFloorRing', 'Nat.log',
                           'EHReflect.Resolution.numericRates'}):
        raise ValueError('Unexpected tower ancestor')
    if {rows[i][2] for i in tower & project} != {'StandardProblem.polynomialLevel'}:
        raise ValueError('External project definitions in the tower')
    print('polynomialLevel checked', len(tower), 'nodes and one standalone project definition')
    tower = closure([lookup['StandardProblem.fourthLevel']])
    tnames = {rows[i][2] for i in tower}
    if tnames & (reject | {'Nat.find', 'Real.instFloorRing', 'Nat.log',
                           'EHReflect.Resolution.numericRates'}):
        raise ValueError('Unexpected tower ancestor')
    if {rows[i][2] for i in tower & project} != {'StandardProblem.fourthLevel'}:
        raise ValueError('External project definitions in the tower')
    print('fourthLevel checked', len(tower), 'nodes and one standalone project definition')
    tower = closure([lookup['StandardProblem.mirrorLevel']])
    tnames = {rows[i][2] for i in tower}
    if tnames & (reject | {'Nat.find', 'Real.instFloorRing', 'Nat.log',
                           'EHReflect.Resolution.numericRates'}):
        raise ValueError('Unexpected tower ancestor')
    if {rows[i][2] for i in tower & project} != {'StandardProblem.mirrorLevel'}:
        raise ValueError('External project definitions in the tower')
    print('mirrorLevel checked', len(tower), 'nodes and one standalone project definition')
    tower = closure([lookup['StandardProblem.uniformLevel']])
    tnames = {rows[i][2] for i in tower}
    if tnames & (reject | {'Nat.find', 'Real.instFloorRing', 'Nat.log',
                           'EHReflect.Resolution.numericRates'}):
        raise ValueError('Unexpected tower ancestor')
    if {rows[i][2] for i in tower & project} != {'StandardProblem.uniformLevel'}:
        raise ValueError('External project definitions in the tower')
    print('uniformLevel checked', len(tower), 'nodes and one standalone project definition')
    tower = closure([lookup['StandardProblem.singletonLevel']])
    tnames = {rows[i][2] for i in tower}
    if tnames & (reject | {'Nat.find', 'Real.instFloorRing', 'Nat.log',
                           'EHReflect.Resolution.numericRates'}):
        raise ValueError('Unexpected tower ancestor')
    if {rows[i][2] for i in tower & project} != {'StandardProblem.singletonLevel'}:
        raise ValueError('External project definitions in the tower')
    print('singletonLevel checked', len(tower), 'nodes and one standalone project definition')
    print('Graph axioms', ', '.join(sorted(expected)))
    print('Graph sha256', hashlib.sha256(path.read_bytes()).hexdigest())
    print('GRAPH PASS')

if __name__ == '__main__':
    verify_graph(sys.argv[1] if len(sys.argv) == 2 else 'dependencies.tsv')

