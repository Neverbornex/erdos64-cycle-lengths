# How to read the formal results

This guide follows the numbering of [IntervalPacking.pdf](IntervalPacking.pdf). Each file is included locally. Start with [Statements.lean](Statements.lean), which prints key definitions and statements, or search [Replay.txt](Replay.txt) for their names.

## The graph model

[HighGirth.lean](HighGirth.lean) is included from [preprint 2](https://github.com/Neverbornex/erdos64-cycle-lengths/tree/a39aa48d798ef460c12d39db4f1e4e0b8ef9dd61/high-girth). In namespace `ListForm`, a graph on `Fin n` is a Boolean adjacency matrix. The predicate `simple` includes positive order, symmetry and a false diagonal. The degree counts neighbors. A circuit is a duplicate-free list with every cyclic successor pair adjacent. The girth test imposes length at least three and the requested lengths are all at least four. This excludes both empty lists and returns along one edge. The physical edges include the last-to-first step and are sorted pairs.

| Claim | File and declarations |
| --- | --- |
| Statement, quantifiers and least threshold | [FamilyReduction.lean](FamilyReduction.lean) · `StageZero.IntervalLower.Forces`, `LeastGirth`, `least_exists` in the same namespace |
| Ordered list including both endpoints | [Tunable.lean](Tunable.lean) · `StageZero.Tunable.interval`, `membership` and [IntervalLower.lean](IntervalLower.lean) · `StageZero.IntervalLower.interval_order` |
| One witness per list position, including repeated requests | [FlexibleWindow.lean](FlexibleWindow.lean) · `StageZero.Flexible.meets` |
| Edge-only equivalence for genuine cycle lengths | [IntervalLower.lean](IntervalLower.lean) · `StageZero.IntervalLower.meets_iff`, `common_degree`, `disjoint` |

The threshold definition permits a different exponent for each graph. In `highFor A (t-1)`, every genuine circuit has length greater than the predecessor of the threshold.

## Upper bound and simultaneous packings

| Paper | File and declarations |
| --- | --- |
| §1, input from preprint 2 | [HighGirth.lean](HighGirth.lean) · `StageZero.Scale.window_deficit`, `linear`, `lower` |
| §§1–2, deletion budget and a common interval | [Simultaneous.lean](Simultaneous.lean) · `StageZero.Simultaneous.collect` and [Tunable.lean](Tunable.lean) · `StageZero.Tunable.Fits`, `room`, `stable` |
| Proposition 2 | [Tunable.lean](Tunable.lean) · `StageZero.Tunable.criterion`, `raw_criterion`, `at_2048`, `at_65536` |
| Parameters used in Theorem 1 | [Leading.lean](Leading.lean) · `Direct.level`, `height`, `fitted`, `refined_upper` |
| §6, even interval plus repeated powers | [Simultaneous.lean](Simultaneous.lean) · `StageZero.Simultaneous.package`, `count`, `lastPower`, `raw` |

## Construction and lower bound

| Paper | File and declarations |
| --- | --- |
| §3, integer coordinates | [NormAudit.lean](NormAudit.lean) · `ConstructionAudit.NormAudit.mul_assoc`, `norm_mul`, `norm_gen`, `mul_star` |
| §3, vertex count and moves | [Scalars.lean](Scalars.lean), [OrderBound.lean](OrderBound.lean), [Moves.lean](Moves.lean) and the supporting box lemmas · `Direct.image_injective`, `vertex_order`, `move_back` |
| §4, labels and closure | [Circuits.lean](Circuits.lean), [Closure.lean](Closure.lean) · `Direct.translate_indexed`, `exact_closure` |
| §4, reduced products | [ModTwo.lean](ModTwo.lean) · `ModTwoAudit.word_not_all_even` and [WordAudit.lean](WordAudit.lean) · `ConstructionAudit.reduced_length`, `choose_scale`, `order_bound` |
| Proposition 3 | [DirectFamily.lean](DirectFamily.lean) · `Direct.construct`, `at_modulus`, `strict_family`, `family_at`, `cubic_family` |
| §5, necessary vertex count | [IntervalLower.lean](IntervalLower.lean) · `StageZero.IntervalLower.exact_cost`, `sharpened`, `lower` |
| §5, comparison and rounding | [FamilyReduction.lean](FamilyReduction.lean) · `StageZero.IntervalLower.comparison`, `floor_bound`, `logarithmic` |
| Theorem 1 and eventual rational form | [Leading.lean](Leading.lean) · `Direct.refined_sandwich`, `rational_sandwich` |

The earlier `StageZero.IntervalLower.sandwich` takes a family hypothesis. The theorem `Direct.cubic_family` supplies it explicitly. The final two theorems have no graph-family assumption. The integer expression with a numerator ending in +526 uses floor division by 511. This equals the ceiling in Theorem 1 because 526 = 16 + 510.

## Rechecking the proof

[DirectReplay.lean](DirectReplay.lean) checks modules in dependency order beginning with Init and Std, preserving the checked kernel environment between modules. It checks safe names after each module and in the final environment. [WordCheck.lean](WordCheck.lean) separately replays the word lemmas. See the [README](README.md) for commands and the scope of the checks.
