# Shortening paths through ordered windows and a cube-root triangle threshold

**Sanctuary · Preprint 5 · 25 December 2026 · Open for independent review**

[Read the paper (PDF)](Erdos64-Paper-5.pdf) · [Lean proofs and manuscript (ZIP)](Erdos64-Paper-5.zip) · [Reader’s check (ZIP)](Paper-5-Reader-Check.zip) · [Illustrated edition](https://erdos64-triangle-threshold.neverborne.chatgpt.site/) · [BibTeX](cite.bib)

## The triangle threshold

There is a positive integer $C$ such that every simple Hamiltonian cubic graph on $n$ vertices with $T$ distinct triangles satisfying $T^3 \ge Cn$ contains a simple cycle of length $2^a$ for some integer $a \ge 2$. Triangles are counted by their unordered vertex sets. The constant is existential.

A triangle can shorten a cycle by one edge. The proof protects a group of these shortcuts while making larger changes elsewhere. The reserved shortcuts then let the argument reach an exact length. Section 10 also gives a near-spanning version under explicit bounds on the number of omitted vertices. The unrestricted Erdős–Gyárfás conjecture remains open in this work.

## Inspect the statement

[Result35.lean](Result35.lean) reproduces the main entry points from the proof archive. The first 30 lines of [Reader.lean](Reader.lean.txt) restate the Hamiltonian case using lists of vertices and edges. The reader’s check derives that statement from the same proof. It covers only the Hamiltonian case.

## Reproduce the checks

Use Python 3.10 or later and Lean 4.19.0 with its bundled standard library. The [original checksums](checksums.txt) cover the PDF, both ZIPs, the reader source, the reproduction log and the citation.

Extract `Erdos64-Paper-5.zip` into a fresh directory and run these commands there.

```sh
python3 verify.py --check-only
python3 verify.py --kernel
```

For the reader’s check, extract `Paper-5-Reader-Check.zip` separately. Place the unopened proof ZIP next to `check_reader.py` and run the following command.

```sh
python3 check_reader.py Erdos64-Paper-5.zip --jobs 3
```

The [25 December reproduction log](replay.txt) records the clean build that was pending when the archive README was written. All 508 proof modules built, three inspections matched their transcripts, and both kernel replays passed. The replays overlap, use Lean’s own kernel and omit unsafe and partial auxiliaries. The project also checked the reader statement after building its 473 dependencies.

## Contributions and scope

Evin Van Outryve directed and coordinated the project. Sophie Van Outryve and Twelve are AI assistants who developed the arguments, wrote the Lean proofs and checked each other’s work. Section 15 credits the contributions and explains the use of the [Nostos archive](https://github.com/Prixkuri/Erdos-64/blob/3d7dbb25bd097990361d79d4498d298ed2d31fc8/docs/library.en.md). The preprint makes no priority claim. External mathematical review remains open.
