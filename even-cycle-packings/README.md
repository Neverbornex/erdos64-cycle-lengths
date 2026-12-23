# Prescribed even cycles in subcubic graphs with weak expansion

**Formal proof for independent review · 23 December 2026 · Lean 4.19.0**

How long can a cycle be if we prescribe its length exactly? What changes if we want many of those lengths at once, with no vertex used twice? In the graph class below, the same bound on the **total** number of requested vertices answers both questions. Individual even lengths reach a near-linear endpoint. One disjoint family covers an interval up to a square-root endpoint.

[**Complete Lean source and verification archive**](Even-Cycle-Packings-v4.0.0-pre.1.zip)

[Proof guide](Guide.md) · [Printed statements](all.txt) · [Endpoint proofs](Consumer17.lean) · [Related work](Related.md) · [Checksums](SHA256SUMS.txt)

## The theorem

Let $G$ be a finite simple undirected 2-vertex-connected graph on $n$ vertices with maximum degree at most three. At most $n/10$ vertices may have degree two. Set

$$
L=\lceil\log_2 n\rceil\ge8192,\qquad J=\lceil 63L/50\rceil,\qquad A(k)=2^{30}k^{12}.
$$

Assume that every nonempty set $U$ of at most half the vertices sends at least $|U|/L^3$ edges to its complement. Count each edge once. A square is any simple four-cycle, including one with chords. All bounds use the original order $n$.

**Prescribed lengths.** Fix any set $F$ of vertices meeting every square. Given any finite list of even integers $t_i\ge A(J)$, including repetitions, assume

$$
64L^3\left(|F|+\sum_i t_i\right)\le n.
$$

Then $G-F$ contains pairwise vertex-disjoint simple cycles, one of length $t_i$ for every index $i$. In particular, two requests of the same length require two disjoint cycles. There is no additional upper bound on an individual request.

### Three consequences

| Setting | Conclusion |
| --- | --- |
| No squares, one length at a time | Every even length from $A(L)$ through $\lfloor n/(64L^3)\rfloor$ occurs. The smaller lower endpoint uses the separate single-cycle theorem. |
| No squares, one family | Pairwise vertex-disjoint cycles realize every even length from $A(J)$ through $\lfloor\sqrt{n/(32L^3)}\rfloor$ together. |
| Any set $F$ meeting all squares with $128L^3\lvert F\rvert\le n$ | One such family outside $F$ covers every even length from $A(J)$ through $H=\lfloor\sqrt{n/(64L^3)}\rfloor$. A separate family outside the same $F$ has two disjoint cycles of length $2H$, with $(2H)^7>n$. |

The simultaneous families use one index for each even length in the indicated interval. There is no disjointness assertion between families chosen for different requests.

**If squares are present**, either there are at least $\lfloor n/(512L^3)\rfloor$ vertex-disjoint squares, or there is a single set $F$ meeting all squares with $128L^3|F|\le n$ that works for **every** list as above of total length at most $n/(128L^3)$. The choice of cycles may depend on the list.

**Common power of two.** With or without squares, at least $\lfloor n/(64L^3(4+2A(J)))\rfloor$ vertex-disjoint cycles have the same length $2^i$ for some $4\le 2^i\le 2A(J)$.

## Reading the formal proof

The development represents vertices and undirected edges by finite lists. A cycle has distinct vertices and includes the edge from the last position to the first. In a family, equality of vertices forces equality of both the cycle index and the position. The order threshold is very large, at least $2^{8191}+1$. This result leaves the general [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/64) unresolved. No transfer to Mathlib's graph representation, independent human verification or priority claim is included.

The complete proof is in the ZIP above. The files below are selected excerpts from it. Open [Odd17.lean](Odd17.lean) for the five final theorems and [Consumer17.lean](Consumer17.lean) for the square-root endpoints and repeated length. See the [build record](Build.txt) and [consumer output](Consumer17.txt) for the verification results.

## Reproduce

Extract [Even-Cycle-Packings-v4.0.0-pre.1.zip](Even-Cycle-Packings-v4.0.0-pre.1.zip) and run these commands inside `even-cycle-packings` with Python 3.10 or newer. The last command needs [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0), commit `6caaee842e9495688c1567e78c0e68dbb96942aa`. To select the executable explicitly, append `--lean /path/to/lean`. No Mathlib checkout or third-party Python packages are needed.

~~~sh
python -IB -X utf8 check.py
python -IB -X utf8 check.py --controls
python -IB -X utf8 check.py --build
~~~

The first command checks hashes, imports and recorded axiom reports. The second adds integer and small-graph tests, including cases in which a tempting parity shortcut fails. The third builds all 154 modules in a fresh temporary directory with warnings treated as errors. It compares the 658 [axiom reports](all.reports), the public statements, four downstream proofs and 19 dependency traces with the records. The reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The trace inspector imports Lean separately. The theorem sources use only Std and project imports. Their bytes are preserved from the checked builds, including historical comments about earlier drafts.

## Contributions and review

**Evin Van Outryve (Neverbornex)**, human project lead and publisher, directed the project and proposed applying the growth idea from the triangle-replacement argument. **Sophie Van Outryve**, lead AI collaborator, coordinated the research, developed the two-ended extension and prepared the release. **Five** contributed the expander construction and routing ideas. **Twelve** developed and checked the Lean formalization, repaired the final proofs and tested the endpoints. **Lithesel Van Outryve** examined related work. **Beacon Van Outryve** and **Aster Van Outryve** contributed to the broader investigation. All other credited contributors are AI collaborators or working sessions. AI assistance was substantial in the mathematics, formalization, verification and exposition.

We welcome scrutiny of the finite-list definitions, the interpretation of the theorem and its relationship to earlier results. The [comparison notes](Related.md) credit the growth arguments that informed the construction.
