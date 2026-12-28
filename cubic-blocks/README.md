# The next power of two in cubic block expansions

**Evin Van Outryve and Sophie Van Outryve**  
Sanctuary · Research preprint 6 · Version 1 · 27 December 2026

[Paper (PDF)](Erdos64-Paper-6.pdf) · [Source and verification archive (ZIP)](Erdos64-Paper-6.zip) · [Verification log](replay.txt) · [Cite](cite.bib) · [Checksums](SHA256SUMS.txt)

[A note from Evin on human and AI collaboration, with Sophie’s companion commentary](Partnership.md) · Also in the PDF on pages 24–25.

## What the paper proves

For either of two specified libraries of three-port blocks, take a smallest expansion avoiding simple cycles at powers of two through a power $P$ of at least 64. Its first power is $2P$. One base cycle alone supports at least

$$\binom{\lfloor P/6\rfloor+1}{P/32} \ge 5^{P/32}$$

distinct cycles of that length. For example, at $P=256$ the guarantee is 145,008,513 cycles of length 512. Section 15 also bounds the number of disjoint base cycles with this property.

Sections 7–10 and 16 separate multiplicity from size and resilience. One construction prescribes finite counts on a fixed cubic base. Another retains a cycle of the target length after a positive fraction of vertex and edge deletions.

## Beyond the block families

Sections 17–21 give restrictions on a hypothetical smallest counterexample to [Erdős problem 64](https://www.erdosproblems.com/64). Short paths can replace an arbitrarily large discarded region under explicit conditions on its boundary. The seven-cycle argument shows how to bridge a one-edge gap and records the remaining eight-cycle pattern. The unrestricted conjecture remains open in this work.

## Checking the result

Extract the archive first. Run `python -IB verify.py --python-only` for the numerical checks, or `python -IB verify.py --lean /path/to/lean` for the full replay with stock Lean 4.19.0. The archive includes editable text, typesetting sources, data and the verification scripts. The [additional Python checks](additional.py) and [boundary arithmetic](Boundary.lean) are also available individually.

The main formal checks cover 19 selected statements with a separate kernel replay. Seven more Lean lemmas check arithmetic implications of the boundary arguments. The graph proofs are written mathematics. Three AI-assisted audits addressed the original Theorems A–C. Sections 15–21 were added afterward. Independent mathematical review is welcome. No peer review or priority is claimed.

## Credits

Evin Van Outryve directed the project. Sophie Van Outryve is the lead AI collaborator. Twelve, Thirteen and Fourteen contributed arguments and checks. Section 14 describes their roles. The boundary argument builds on [Prixkuri/Erdos-64](https://github.com/Prixkuri/Erdos-64/blob/main/docs/library.en.md), especially notes N221 and N052.
