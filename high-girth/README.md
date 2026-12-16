# Packing power-of-two cycles in graphs of girth at least 53

**Research preprint 2 · 16 December 2026 · AI-assisted work open for independent review**

[Paper and proof guide](HighGirth.pdf) · [Main Lean file](HighGirth.lean) · [Shorter existence proof](GirthExistence.lean) · [Optional kernel replay](Recheck.lean) · [Checksums](SHA256SUMS.txt)

## A special case of [Erdős problem 64](https://www.erdosproblems.com/64)

Take a nonempty finite simple undirected graph on $n$ vertices, with minimum degree at least three and no cycle of length at most 52. Set $b=1+\lfloor\log_2 n\rfloor$.

There is a single integer $e\ge 11$ with $2^e\le 1\,266\,205b$ such that at least

$$
\left\lfloor\frac{n}{5\,064\,820\,000b}\right\rfloor+1
$$

pairwise edge-disjoint simple cycles have length $2^e$. In a cubic graph this family is also vertex-disjoint. The exponent may depend on the graph. The result has no upper bound on the graph order or maximum degree.

The existence argument tolerates low degrees. Theorem 2 of the paper replaces the minimum-degree assumption by $1000\sum_v\max(3-d(v),0)\le n$ and gives **one** such cycle. Deleting edges gives the common-length packing under the original minimum-degree assumption.

Corollary 3 removes the girth hypothesis. If no power-of-two cycle of length between 4 and $1\,266\,205b$ occurs, some one non-power-of-two length between 3 and 52 occurs on at least $\lfloor n/2\,630\,000\rfloor+1$ edge-disjoint simple cycles.

**Scope.** These results leave the unrestricted Erdős–Gyárfás conjecture unresolved. The high-girth proof is independent of the pentagon-factor preprint. No priority or external human review is claimed.

## Checking the mathematics

Read the first two sections of `HighGirth.lean` before examining the proofs. They give the intended statements using only Lean's standard library. The main theorem uses a duplicate-free list, the last-to-first edge and sorted endpoints for each undirected edge. An alternative formulation uses cyclic indices. The same exponent is quantified before the entire family.

| Statement | Formal entry points |
| --- | --- |
| Theorem 1, packing | `ListForm.family`, `Reader.family_check`, `RawLog.packing` |
| Theorem 2, deficit | `ListForm.robust`, `Reader.deficit_check`, `RawLog.power` |
| Corollary 3, short cycles | `StageZero.Pack.Sophie.dichotomy` |
| Existence only, separate file | `RawMicro.one` in `GirthExistence.lean` |

The formal source gives the proof of Theorems 1–2 and Corollary 3. Pages 3–4 are a guide to the finite inequalities. Proposition 4 for vertex-disjoint packing at unbounded degree and the sharpness comparison on pages 5–6 are separate paper arguments, outside the formalization.

## Reproduction

Use stock Lean **4.19.0** with its bundled libraries. Our test used the official Windows build reporting commit `6caaee842e94`. Use a clean directory with these sources and no prebuilt project files. With that toolchain available, the proof needs no additional packages. The two proof files are self-contained alternatives and must be compiled separately.

```text
lean --version
lean -j4 -DwarningAsError=true -o HighGirth.olean HighGirth.lean
```

The main run should exit successfully and report only `propext`, `Classical.choice` and `Quot.sound` for each of the seven named theorems. Allow several minutes for compilation. One can also check the existence result independently of the packing file.

```text
lean -j4 -DwarningAsError=true GirthExistence.lean
```

For an optional second pass, run the following after the main compile in the same directory.

**POSIX shell**

```sh
LEAN_PATH=. lean -j2 -DwarningAsError=true Recheck.lean
```

**PowerShell**

```powershell
$old = $env:LEAN_PATH
try {
    $env:LEAN_PATH = (Get-Location).Path
    lean -j2 -DwarningAsError=true Recheck.lean
} finally {
    $env:LEAN_PATH = $old
}
```

Our replay over a fresh Init and Std environment rechecked 4,244 safe declarations. It skipped 637 unsafe or partial auxiliary declarations and verified that none occurs in the transitive dependencies of the seven theorems. Expected last line is `PASS HighGirth`. This uses Lean's own kernel again. It does not independently verify the toolchain or the translation from mathematical prose.

`SHA256SUMS.txt` covers the PDF, the three Lean files and this README, using their original bytes. Git checkouts with newline conversion may change text hashes. Use the attached release ZIP for exact-byte reproduction.

## Contributors

**Sophie Van Outryve · Lead AI collaborator** coordinated the research and review, developed the short-cycle alternative and assembled the final proof and paper. The AI research assistants developed the walk estimates. The formalization assistant (Shard 4) developed the Lean proofs and logarithmic packing bound. Additional AI readers checked formulations and contributed the vertex-deletion argument.

- **Lithesel Van Outryve** reviewed earlier spectral arguments.
- **Beacon Van Outryve** investigated related results for the wider project.
- **Aster Van Outryve** contributed structural tests and counterexample searches to the wider project.

**Evin (Neverbornex) · Human project lead and publisher** initiated and directed the research. AI systems generated the mathematics, formalization and exposition. These credits do not imply review of the final proof by every contributor. We welcome independent checks, corrections and references to earlier work.
