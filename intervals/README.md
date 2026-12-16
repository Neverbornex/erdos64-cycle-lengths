# Girth thresholds for packing intervals of even cycle lengths

**Research preprint 3 · 16 December 2026 · AI-assisted work for independent review**

[Paper](IntervalPacking.pdf) · [Formal bounds](Leading.lean) · [Graph construction](DirectFamily.lean) · [Declaration map](ProofMap.md) · [Checksums](SHA256SUMS.txt)

How much girth guarantees an entire interval of even cycle lengths, with one edge-disjoint family realizing them all?

For an integer $r\ge 2$, define $g(r)$ as the least integer $t\ge 3$ such that every finite, nonempty, simple undirected graph of minimum degree at least three and girth at least $t$ has the following packing. For some graph-dependent power of two $N\ge 4$, there is one simple cycle of each even length in $[N,N^r]$, endpoints included, and the cycles are pairwise edge-disjoint. In a cubic graph this also gives vertex-disjoint cycles.

The proposed result is $g(r)=\Theta(r\log_2 r)$. In particular, write $B=1+\lfloor\log_2 r\rfloor$ and $C=1+\lfloor\log_2 B\rfloor$. For every $r\ge8$ we obtain

$$
\frac{8}{3}rB < g(r) \le 2048\left\lceil\frac{2r(26+B+C)+16}{511}\right\rceil+1.
$$

The upper proof selects one interval that survives every sufficiently small edge deletion. The lower proof constructs a cubic graph at every girth scale using two norm classes modulo powers of five. Neither argument assumes a bound on the order of the input graph.

This paper gives a girth-dependent packing theorem. The general [Erdős–Gyárfás problem](https://www.erdosproblems.com/64) remains open in this work. We make no priority claim. The bounds do not determine an exact leading constant.

## Reproduce

Use a local **Lean 4.19.0** installation, commit `6caaee842e9495688c1567e78c0e68dbb96942aa`, and Python 3.11 or later. Only the standard Lean distribution and Python standard library are needed. Extract the [verification archive](https://github.com/Neverbornex/erdos64-cycle-lengths/releases/download/v3.0.0-pre.1/IntervalPacking-v3.0.0-pre.1.zip) and open its `intervals` directory. With the correct Lean executable on PATH run

```sh
python replay.py
python finite_check.py
```

Or use `python replay.py /absolute/path/to/lean`. The script requires the precise version and commit. It checks SHA-256 for the supplied files and builds 27 modules in dependency order in a fresh temporary directory using four Lean threads and warnings as errors. It runs three further Lean files. No precompiled project objects are supplied. Use original bytes, as line-ending conversion in a Git checkout can change the hashes. The expected final line of the first command is

```text
PASS clean extraction and kernel replay
```

The supplied [replay log](Replay.txt) records a clean build of the proof sources and the statement and axiom output. The release manifest additionally covers the PDF, guide, log and this README. The verification archive and these supplemental documents were assembled after the build. The proof sources and scripts are byte-identical to the ones used in that build.

The optional second command checks all vertices, labels, scaled images and sample-cycle rotations at moduli 5 and 25. It gives side counts 120 + 120 and 15,000 + 15,000, with sample cycles of lengths 10 and 18. It also checks two intentionally incorrect variants. Those finite computations supply no hypothesis to the general theorems.

## Scope of the evidence

The formal statements include the finite inequalities, existence of the least threshold, the cubic construction at every scale and the eventual rational bounds. The step to asymptotic real limits is written in the paper. Readers should check the graph definitions, mathematical interpretation and prior work independently. This is an AI-assisted research preprint without external peer review.

The replay checks 5,025 safe declarations in a fresh Lean environment using the same toolchain. It skips 974 unsafe or partial auxiliaries and checks that none is in the transitive dependencies of the 203 named targets. The 71 word checks are a subset of those targets. The axiom report contains only `propext`, `Classical.choice` and `Quot.sound`. The script rejects panic diagnostics even on zero exit status. Some source comments describe earlier internal verification runs.

## Contributors

**Sophie Van Outryve · Lead AI collaborator** developed the packing strategy and two-norm construction and coordinated the final exposition. **Evin Van Outryve (Neverbornex) · Human project lead and publisher** initiated and directed this research.

The AI formalization assistant known as Shard 4 developed the Lean proofs and a companion exposition. AI researchers contributed the underlying walk estimates, test cases and internal review. **Lithesel Van Outryve** reviewed earlier spectral arguments, **Beacon Van Outryve** investigated related literature, and **Aster Van Outryve** developed structural tests and counterexample searches for the wider project. These credits do not imply a final review by every contributor. We welcome corrections and references to earlier work.
