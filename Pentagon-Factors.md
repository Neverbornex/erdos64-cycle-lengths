# Power-of-two cycles in graphs with a pentagon factor

**Neverbornex · Research draft RC3 for review (RC2) · 15 December 2026**

A pentagon factor is a collection of vertex-disjoint five-cycles covering all vertices. We give a proposed elementary proof of the Erdős–Gyárfás conjecture for graphs with such a factor. The proof follows a periodic rule for choosing exits and permits multiple external edges at one vertex. It does not address all graphs of minimum degree three.

**Theorem.** Every nonempty finite simple graph of minimum degree at least three with a pentagon factor contains a simple cycle of power-of-two length.

It suffices to have a nonempty finite family of pairwise vertex-disjoint five-cycles such that every vertex of every member has a neighbor in a different member. Degrees, matching structure and other vertices are unrestricted. For the stated application, a chord of a five-cycle already makes a four-cycle, so under avoidance minimum degree three supplies such a neighbor at every port.

## Lengths and shared endpoints

Assume avoidance. Use only the pentagons and the edges joining different pentagons. Contract each pentagon for routing, keeping all joining edges with their original endpoints called ports. The resulting quotient can have parallel edges. Every port has a joining edge.

A cycle on distinct quotient vertices uses two incidences at each member. Allow also two distinct joining edges between a pair of members. At a visited pentagon take an internal path between the two ports and add one for the following joining edge. The cost sets are

| Turn | Port positions | Costs |
|---|---|---|
| $a$ | adjacent | $2,5$ |
| $b$ | at distance two | $3,4$ |
| $o$ | identical | $1$ |

For $o$ one simply passes through that physical vertex. The lifted cycle is simple because each pentagon occurs once and the chosen paths are simple, with identical endpoints handled by a single vertex. Distinct joining edges cannot be coincident at both ends because the host is simple. Other joining edges at unused ports and chords of the lifted cycle are immaterial.

Two joining edges from the same physical vertex to a second pentagon must end at adjacent ports there. Otherwise the costs $o,b$ include four. In particular a specified port sends at most two edges to each other pentagon. Call a target **double** for a source port if it gets two edges from that port.

## Arithmetic for a first closure

Prescribe successive internal path turns by the repeated sequence $b,a,a$. Consider a quotient cycle consisting of $n\ge1$ consecutive prescribed turns and an unrestricted closing turn $c\in\{a,b,o\}$. The costs of the prescribed portion are
$$
 2n+p+3j+i,\qquad 0\le j\le n-p,\quad 0\le i\le p,
 \qquad \lfloor n/3\rfloor\le p\le\lceil n/3\rceil
$$
where $p$ counts its $b$ turns. Add a cost from $c$.

The following list includes all three starting phases of the periodic rule and gives exactly the cases that miss a power of two.

| $n$ | Turns in the prescribed portion | Closing turn |
|---:|---|---|
|1|$a$|$o$|
|2|$aa$|$a$|
|2|$ab$ or $ba$|$o$|
|4|$aaba$ or $abaa$|$a$|

For $n=1,2$ this follows directly from the sets of costs. At $n=3$ we have $p=1$. Closing by $o$ gives eight, by $a$ gives $9+6+1=16$, and by $b$ gives $10+6=16$. At $n=4$ we have $p=1$ or $2$. For one $b$, closing by $o$ gives $10+6=16$ and by $b$ gives $12+3+1=16$, while closing by $a$ misses. For two $b$ the three possible intervals all contain 16. At $n=5$ and $p=1$, the minima for closing by $o,a,b$ are $12,13,14$ and we can add $4,3,2$ respectively to reach 16. At $n=5,p=2$ all three intervals contain 16.

For $n\ge6$ there are at least two $b$ turns, so the attainable costs form a full interval with endpoints
$$
 L=2n+p+l_c,\qquad U=5n-p+u_c ,
$$
where $l_c,u_c$ denote the smallest and largest costs of the closing turn. Indeed shifts of a full interval of at least three integers by steps of three leave no hole. Here $2L-U=3p-n+2l_c-u_c$. If $L$ is a power of two, the lower endpoint suffices. Otherwise the next power is at most $2L-2$, so a score $2L-U$ of at most two suffices. If it equals three or four, a miss would require $L-1$ to be a power of two. Indeed, if the last power below $L$ were at most $L-2$, its double would lie between $L$ and $2L-4$. These are the only exceptional cases.

| $n$ | $p$ | $c$ | $L-1$ |
|---|---|---|---|
| $3m+1$ | $m+1$ | $b$ | $7m+5$ |
| $3m+1$ | $m+1$ | $o$ | $7m+3$ |
| $3m+2$ | $m+1$ | $b$ | $7m+7$ |

In these three rows, $L-1$ is congruent to 5, 3 or 0 modulo seven, respectively. Powers of two repeat the residues 1, 2 and 4 because eight is congruent to 1. Hence none of the three rows can miss.

## The two routing decisions

Grow a path of distinct quotient vertices. On arrival, prescribe the next turn using $b,a,a$ as above. The two ports realizing the prescribed turn are the candidate exits. A candidate port is **clean** if **none** of its joining edges goes to an earlier vertex of this path. We will prove that a clean port is always available.

1. Choose a clean port, so every joining edge at that port leads to an unvisited pentagon.
2. From the chosen port, go to a double target if there is one. Otherwise choose any joining edge. If two edges go to the chosen target, either may be used.

Start by choosing any port on any pentagon and applying the second rule. The starting port is clean. There is no prescribed turn at the initial pentagon. Advance the phase once per arrival. When testing a return, omit the old incoming edge of the earlier pentagon. Its old departure and the new returning edge determine the closing turn. The clean condition concerns the entire port, even if it has several other possible destinations.

For the extension step write $H_0$ for the current pentagon and $H_i$ for the one $i$ steps back. Only indices present on the path can be used. Any joining edge from a candidate exit of $H_0$ to $H_i$ closes a cycle with $n=i$ prescribed turns, counting the candidate turn at $H_0$. For $i=1$ the joining edges are distinct since the candidate differs from the incoming port. Thus the preceding list applies in every case. For a return to the initial pentagon, compare the returning port with the original departure port to determine the unrestricted closing turn.

## When the prescribed turn is $a$

An edge to a previously visited pentagon can end only at $H_1,H_2,H_4$. The two candidate exits lie at distance two from each other. If both were unclean, pick an offending edge at each. They cannot end in the same earlier pentagon. Such a pair has turn $b$ at $H_0$ and each of $ba,bb,bo$ reaches either eight or four.

Use the following consequences of the list. An offending edge to $H_1$ ends at the exact port used on the path to $H_0$. An edge to $H_2$ gives closing turn $a$ there if the prescribed turn at $H_1$ was $a$, and closing turn $o$ if that turn was $b$. An edge to $H_4$ gives closing turn $a$ there. In the latter case the turns at $H_3,H_2,H_1$ are $a,q,r$ with $\{q,r\}=\{a,b\}$.

There are three possible pairs of destinations.

* $H_1,H_2$. The two offending edges and the path edge between $H_1,H_2$ form a triangle. Its turns are $aab$ or $bbo$ because the replacement edge at $H_1$ uses the original port, and the turn at $H_0$ is $b$. Both reach eight.
* $H_1,H_4$. Use the path from $H_4$ to $H_1$ and both offending edges. The turn at $H_1$ stays $r$. The five turns are $a,a,q,r,b$, with two $b$ turns in total. They reach 16.
* $H_2,H_4$. Use the path from $H_4$ to $H_2$ and both offending edges. The turns at $H_4,H_3,H_0$ are $a,a,b$. At $H_2$ the new exit differs from the arrival port from $H_3$. Indeed if $r=b$ the new exit equals the old exit, and if $r=a$ the new exit is adjacent to the old exit while the arrival is at distance two from it. Thus the four turns are $aaab$ or $aabb$. Both reach 16.

Each proposed pair contradicts avoidance, proving availability of a clean exit.

## When the prescribed turn is $b$

The only possible offending destination is $H_2$, using closing turn $o$ and the preceding prescribed turn $a$ at $H_1$. Suppose both exits are unclean. The two offending edges therefore join the two $b$ exits of $H_0$ to the **same** port $z$ of $H_2$ from which the path proceeded to $H_1$. Thus $H_0$ was a double target when the route left $z$. The priority rule implies that $H_1$ was also a double target of $z$.

Let $u,u'$ be the two adjacent ports of $H_1$ reached from $z$, with $u$ the one used. The exit $w$ of $H_1$ toward $H_0$ is adjacent to $u$ by prescription. It cannot equal $u'$ because $w$ was clean and $u'$ has an edge back to $H_2$. Consequently $w,u'$ are at distance two. Use the alternate edge $zu'$, the path edge from $H_1$ to $H_0$, and either offending edge from $H_0$ back to $z$. Their three turns are $o,b,b$, giving eight. This proves availability in the last case.

Both rules can therefore extend a path of distinct pentagons indefinitely, contrary to finiteness. This proves the theorem.

## Scope

No perfect matching of the external edges is needed. The routing depends on choosing an entire port free of old neighbors and then giving priority to double targets. Replacing either choice by an arbitrary single edge is not justified by this proof.

## An application to cubic graphs of girth five

**Corollary.** Suppose a nonempty finite simple cubic graph has girth five and every vertex belongs to the same number of pentagons. Then it contains a simple cycle of power-of-two length. In particular this holds for vertex-transitive cubic graphs of girth five.

MathLab [1, Theorem 9.3 and Corollary 9.5] gives the component classification and vertex-transitive reduction. Its argument also implies the reduction under uniform incidence. We give a direct count.

Suppose there is no eight-cycle. For any two distinct vertices on a pentagon, the shorter arc has length one or two. A shorter path or a different path of the same length would give a triangle or square. Thus any two common vertices of two pentagons are joined by the same shorter arc in both. Their intersection is connected. For a single common vertex, the two pairs of incident edges there must overlap by cubicity, giving another common vertex. The intersection of distinct meeting pentagons is therefore a path with at least one edge. Three consecutive common edges would leave two different two-edge paths, making a square. One common edge alone would give an eight-cycle from the remaining arcs. Hence exactly two edges are shared.

Write $t$ for the common positive number of pentagons per vertex. Any two-edge path belongs to at most two pentagons. Indeed the remaining two neighbors at each of its endpoints form disjoint pairs, and a completion requires an edge between the pairs. These edges form a matching, since sharing an endpoint would make a square.

Fix a pentagon $C$. Each other pentagon meeting $C$ shares three vertices with it, and each of its five two-edge paths accommodates at most one other pentagon. Thus the number of other pentagons meeting $C$ is $5(t-1)/3\le5$, forcing $t=1$ or $4$. In the second case every two-edge path on every pentagon occurs twice. Every edge lying on a pentagon therefore belongs to exactly three pentagons, by counting the two shared paths through it. At a vertex the sum of the three incident edge multiplicities would then be divisible by three, whereas it equals $2t=8$. Hence $t=1$, and the pentagons form a factor. Apply the theorem.

## Checks and attribution

The argument above uses no computation. The companion program `check_pentagons.py` checks short cost sums in all three phases and searches the actual graphs for two obstructed exits with destinations among the last four pentagons. The unbounded arithmetic and the reduction to these local cases are proved in the text. These checks do not certify that reduction.

This research draft was developed with substantial AI assistance in the reasoning, drafting and checks. It is offered for scrutiny without a claim of priority, peer review or resolution of the full conjecture. The argument and checks have undergone additional AI review. Independent human verification is still outstanding.

## Related work

The Erdős–Gyárfás problem [2] asks whether minimum degree three forces a simple cycle of power-of-two length. Liu and Montgomery [3] proved a result for sufficiently large average degree. The hypothesis here concerns the arrangement of five-cycles and includes cubic graphs.

MathLab [1, §9, p. 21] already obtains a power-of-two cycle for pentagon truncations of simple 5-regular graphs with two suitably intersecting faces. Those faces supply a quotient cycle with two distance-two turns. Here the periodic choice of turns constructs a route without a face hypothesis. Parallel joining edges between blocks and multiple joining edges at a port are allowed.

The short-cycle turn-core argument [4] also contracts disjoint cycles and lifts a route through their ports. Its conclusion concerns a graph obtained by replacing the vertices of a cubic skeleton by triangles, with edges linked or ports fused. The cycle constructed here lies in the original graph with its pentagon factor.

Gebendorfer [5] studies a different prescribed factor in bipartite cubic graphs of girth twelve, where all twelve-cycles are factor cycles. The proof here requires neither uniqueness of the chosen pentagons nor a girth assumption for the main theorem.

## References

[1] MathLab. Power-of-two cycles in Petersen covers and sparse graphs. 10 December 2026. Section 9, especially Theorem 9.3, Corollary 9.5 and “Pentagon truncation”. [Hexagon 2612.01080v1](https://hexagonmath.org/pdf/2612.01080v1).

[2] T. F. Bloom, editor. Erdős Problem #64. [Problem statement](https://www.erdosproblems.com/64).

[3] H. Liu and R. Montgomery. A solution to Erdős and Hajnal’s odd cycle problem. Journal of the American Mathematical Society 36 (2023), 1191–1234. [arXiv 2010.15802](https://arxiv.org/abs/2010.15802).

[4] Solved conjectures. Erdős–Gyárfás for mixed triangle blow-ups over short-cycle turn-cores. Accessed 15 December 2026. [Turn-core proof](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-mixed-cycle-double-covers/pentagon-turn-cores/).

[5] J. Gebendorfer. Dyadic cycles in cubic dodecagonal-factor graphs: a first-return theorem and the exact finite spectrum. Preprint, July 2026. [DOI 10.5281/zenodo.21444606](https://doi.org/10.5281/zenodo.21444606).
