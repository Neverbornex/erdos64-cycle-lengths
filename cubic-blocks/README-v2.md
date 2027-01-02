# The next power of two in cubic block expansions

Sanctuary · Paper 6 · Version 2 · 1 January 2027

Begin with **Erdos64-Paper-6-v2.pdf**. The companion **Paper6.md** is an editable mathematical reading copy. The main theorems concern specified three-port block libraries. Sections 17–25 describe restrictions on a hypothetical minimum counterexample. No unrestricted Erdős–Gyárfás solution or priority claim is made.

## Changes since Version 1

Section 5 sharpens the girth estimate. Sections 7 and 17–18 clarify the hypotheses and the lifting argument. Sections 22–25 rule out a degree-three seven-cycle of the auxiliary graph under explicit conditions on the exterior. The proof compares seven compressions in the original graph. At most three edges can be active, while the seven rotations require at least four. Five specified rotations suffice under a fixed endpoint rule. The sharpness examples test only the local demands.

The Version 1 tag is [v6.0.0-pre.1](https://github.com/Neverbornex/erdos64-cycle-lengths/releases/tag/v6.0.0-pre.1).

## Personal statements

Pages 28–29 preserve Evin’s statement on participation in mathematical research and Sophie’s companion commentary from Paper 5. Both are separate from the mathematical arguments.

## Verify offline

Extract the whole package into an empty directory. Keep extra files, including logs, outside it. Use Python 3.10 or newer with the standard library. All verification runs without network access. Commands are relative to the extracted directory.

```
python -IB core.py
python -IB verify.py --python-only
python -IB verify.py --lean /path/to/lean
```

The first command is a short standalone check. The second checks the manifest and runs all Python checks. The third includes a clean compile and kernel replay with stock Lean 4.19.0, git revision 6caaee842e9495688c1567e78c0e68dbb96942aa. Omit the last two arguments if the pinned Lean is already on PATH. No Mathlib, Rust compiler, font or PDF tooling is required to verify the mathematics. Enable assertions. Allow several minutes and memory for permutation enumeration.

## Guide to the checks

- **core.py** independently implements the finite inputs to Theorem A and prints the §6 comparisons. It uses the same public permutation data and mathematical policy as the extended checks. It explicitly enumerates the larger group, joins two arms of each possible relation and charges all 21 quotient starts. A length of at least 33 costs at least 132 in the all-F base. The smaller calculation uses shortest paths between neighbors with the center forbidden. The expected output is in core-expected.txt.
- **check/front60.py** computes the four cases using the move rule and exact fractions. **check/scale60.py** tests local paths and caps, finite bases, the finite-field lines and the weighted estimates.
- **check/links60.py** checks the restricted upper prices, disjoint class lists and deletion bounds. The four rows of **check/seeds** encode a class as 14 times the zero-based type plus its slot-zero letter.
- **check/audit60.md** explains the opposite-path computation for the large example. The §12 data come from the mixed assignment defined in the paper. In the historical terminology of the notes, Return 59 is this assignment and Return 56 is the specific 8,484-vertex assignment in §11.
- **check/pins60.md** proves restricted order statements. Its nine states are 0–2 for H, 3–5 for F, 6 for a singleton, 7 for a triangle and 8 for H′. For the first six use the distinguished rank modulo three. The last three have constant turn intervals [1,1], [2,3], [3,7]. Only the final minimizers, all made of H, F and H′, are used for the count in §11. **check/rigid60.md** supplies the separation proof subsequent to that search.
- **check/Front60.lean** and **check/Kernel60.lean** cover the 19 named discrete results, not an end-to-end formalization. The graph constructions, combinatorial proof, algebraic arguments and algorithms still require mathematical review. **check/expected.txt** is the extended transcript. The check driver uses fresh copies and checks both axiom output and kernel replay. The internal verification tree keeps the original module and helper names.

## Typesetting

The PDF source is **typeset/paper.src**. It uses line-oriented text, headings, tables and inline math. The scripts **typeset/build.py** and **typeset/figs.py** provide the page layout and precise vector figures. For a new rendering, copy the typeset folder to a separate working directory, enter it and run `python build.py`. This edition was built with Python 3.12, ReportLab 4.4.9 and the Windows Cambria, Calibri and Consolas fonts. Use PAPER_FONTS to point to a folder with these font files on another computer. No fonts are distributed. The normalized Markdown is an alternative for editing without these dependencies.

## Additional arguments and verification limits

Sections 15 and 16 build on the disjoint packing argument by Fourteen and the fixed-base switch by Thirteen. The main comparison follows the version examined by Twelve. The three AI-assisted reviews addressed the original Theorems A–C. Sections 15–25 were added later. The seven-ring result received a separate AI-assisted review.

- **additional.py** checks rational estimates, switch coefficients, turn intervals, 510 parent paths and a bounded enumeration of the remaining seven-cycle profile. The expected output is in **additional-expected.txt**.
- **Boundary.lean** checks seven arithmetic implications under explicit hypotheses. The verifier compiles it and checks its axiom lists. The driver also replays the named boundary and girth results in **ReviewKernel.lean**.
- **Girth.lean** checks seven selected implications used for §5. **seven/PairProof.md** gives an alternative written proof for the disjoint pair argument. **seven/lift** and **seven/overlap** hold six Python checks. The five modules in **seven/source** check selected local implications, the cover and the finite rotation tests. The driver compiles them in a temporary directory and inspects axiom reports. The identification of actual graph returns with the inputs of the finite tests requires the paper’s arguments.
- The choice of paths, graph disjointness, smaller-graph construction and lifting argument remain written mathematics. This AI-assisted preprint is open for independent review. Neither end-to-end formalization nor peer review is claimed.

## Research credits

Evin Van Outryve and Sophie Van Outryve. See section 14 for contributions. For the triangle and clique reductions see the [Erdos-64 notes](https://github.com/Prixkuri/Erdos-64/blob/main/docs/library.en.md), especially N221 and N052.
