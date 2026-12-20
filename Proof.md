# Two bounds on free sets in graphs without a four-clique

Let β be the largest size of a set containing no entire inclusion-maximal clique
of size at least two. Write R(t) for the least order at which every triangle-free
graph has an independent set of size t. All graphs are finite, simple and undirected.
Write H(n) for the largest t guaranteed in this last statement at order n.

The following implications concern every graph without a four-clique on n vertices.
The listed Ramsey inequalities are hypotheses. No upper bound on H is part of either implication.

* If R(5) ≤ 14, R(7) ≤ 23, R(9) ≤ 36 and R(11) ≤ 50, then
  β ≥ min(H(n),15) for n ≥ 85. If also R(15) ≤ 87 then β ≥ 15 for n ≥ 87.
* If R(6) ≤ 18, R(8) ≤ 28, R(10) ≤ 42 and R(12) ≤ 59, then
  β ≥ min(H(n),16) for n ≥ 97. If also R(16) ≤ 98 then β ≥ 16 for n ≥ 98.

The complements of free sets are precisely the clique transversals, so τ = n−β.
The first conclusion gives τ ≤ n−H(n) wherever H(n) ≤ 15 in its range (n ≥ 85).
The second gives it wherever H(n) ≤ 16 in its range (n ≥ 97). See Core/UpstreamCheck.lean.
Note that OrderBounds.transfer encodes this ceiling guard explicitly as
`(85 ≤ n ∧ Erdos151.H n ≤ 15) ∨ (97 ≤ n ∧ Erdos151.H n ≤ 16)`; non-emptiness of that guard
is not formalized in this repository. Order 70 and the full Erdős #151 conjecture remain open.
Core/Compare.lean relates the two representations of sets and graphs, includes the
supremum and infimum steps, and treats the exact-size convention for independent sets.

## Pair selection at several target sizes

Call an edge lone if it belongs to no triangle in the original graph. A free set
is exactly a set spanning neither a lone edge nor a triangle. A mark is a specified
edge whose endpoints cannot both be taken. All restrictions to U preserve the
test for lone edges in the original graph. Use B(r,t) for the following assertion.
In any U of size at least r one can take t free vertices avoiding the marks,
when the marks are all edges inside two disjoint blocks of at most four vertices
each, each block triangle-free, at most six marks in total. Cross edges are allowed.

In a local colouring every mark is red and no triangle is monochromatic. For a pair
of blocks such a colouring exists on their union. Bipartition each block, giving
the two parts consecutive positions of a pentagon, with disjoint positions for the
two blocks. Use red sides and blue diagonals. At the top step we alternatively allow
any three marks with no marked triangle. For these the pentagon labelling on the
endpoints follows by the cases in Core/MarkLabels.lean. The five-mark step requires
the local colouring explicitly.

Suppose that |U| ≥ R(t), the marks have at most eight endpoints, and their endpoints
admit a local colouring. If the selection fails, a local colouring on U is impossible.
Indeed, red edges together with lone edges form a triangle-free graph. Every triangle
in G[U] has a red edge. An independent t-set in that projection would work.
Minimize the edge set of an obstruction inside U, keeping exactly those mark
requirements whose edges remain. Call an active vertex ordinary if it is not a
marked endpoint.

We use the following extraction details, formalized in Core/PairCore.lean.
Every ordinary vertex has at least eight neighbours in the obstruction. In fact,
a partition of its link with at most one edge internal to the parts would extend
a colouring after vertex deletion. Colour the two sets of spokes oppositely,
choosing the orientation to break the one possible internal triangle. Every
triangle-free link on at most seven vertices has this partition. For maximum
degree at most two, alternate on each component, with at most one odd cycle.
Otherwise take a maximum neighbourhood and its complement. At most three
vertices other than the centre remain in the complement. Two internal edges
force a three-vertex path and maximum degree three. Move the middle vertex
across. Each edge incident to an ordinary vertex belongs to at least two
obstruction triangles, by deletion and restoration of that edge.

There exist two adjacent ordinary vertices x, y. Otherwise either the endpoint
colouring suffices, or an ordinary vertex sees all eight endpoints. In the
latter case the endpoints span no triangle, so make their edges red and all
other obstruction edges blue. Write c for the common-neighbour count in G[U].
Take X to be the obstruction neighbours of x other than y that miss y in G,
and define Y symmetrically. Then
`c ≥ 2, c+|X| ≥ 7, c+|Y| ≥ 7, c+|X|+|Y| ≥ 10`.
For the last bound, if the obstruction has s common neighbours then its
degree at y is at least s+4. The common neighbours are independent, and
the complement of this class in the link contains an isolated x and at
least two edges. Count the union of the two neighbourhoods less x and y
using degrees at least 8 and s+4. Each pool X,Y is triangle-free.

If d is a centre's degree in G[U], and p vertices cover the marks in its
neighbourhood, then d ≤ t−1+p. Otherwise that neighbourhood minus the cover
works. For two blocks, one block contributes at most two to the sum of cover
sizes at adjacent centres. A cover of size one suffices on any proper subset
of a four-vertex triangle-free block. If the whole block occurs at one
centre, no edge of it occurs at the other since common neighbours are independent.
Hence for t ≤ 6 the two degrees, each at least 8, would sum to at most
2(t−1)+4 ≤ 14. This proves B(r,t) when r ≥ R(t) and t ≤ 6.

Now assume B(s,t−2), and let m be the number of input marks. We claim selection
at t under the endpoint and local colouring conditions above when

    |U| ≥ R(t)  and  |U| ≥ s + 2t − 12 + m.

Choose A ⊆ X and D ⊆ Y with c+|A|+|D| ≥ 10, both sizes at most four and
at most six internal edges altogether. For c = 2 choose four of five points
on each side with at most three edges. Otherwise the five four-subsets on
a side would each span four edges, yet their total is divisible by three.
For c = 3 choose four and three, for c = 4 three and three, for c = 5
three and two in the available order, and for c ≥ 6 at most four points
in total. These choices use the pool bounds and triangle-freeness.

Remove the two neighbourhoods except A and D, then one endpoint of each
surviving mark visible from neither centre. A mark is visible when both
endpoints are neighbours. If p marks are visible, their two counts sum to p,
again by exclusion of four-cliques. Each visible mark costs at most one in
the degree bounds. Thus at least

    |U| − 2(t−1) − p + 10 − (m−p) ≥ s

vertices remain. Any visible mark that survives lies inside one of the
two new blocks. Apply B(s,t−2) to the surviving parts of A and D and add
x,y. No selected point sees both, no selected pair in either block is adjacent,
and each edge just added belongs to an obstruction triangle. This proves the
claim (Core/Descent.lean). It gives the following two chains, in order of use.

| t | r | input marks at most | needed s |
|---|---|---|---|
| 5 | 14 | 6 in blocks | base |
| 7 | 23 | 6 in blocks | 14 |
| 9 | 36 | 6 in blocks | 23 |
| 11 | 50 | 3, no marked triangle | 36 |
| 6 | 18 | 6 in blocks | base |
| 8 | 28 | 6 in blocks | 18 |
| 10 | 42 | 6 in blocks | 28 |
| 12 | 59 | 5 with local colouring on at most 8 endpoints | 42 |

## From a star to a transversal

The underlying star and rank arguments come from the order-71 library credited
in NOTICE. The Lean files include the proofs, with degree and order as parameters.
Here are their interfaces and the arithmetic that changes with the target.

If G has an edge colouring without a monochromatic triangle, use the projection
as above with no marks, to get H(n) free vertices. Otherwise choose a minimal
obstruction F in G, this time without marks. Suppose no free (k+4)-set exists.
Each neighbourhood is free, so every degree in G is at most k+3.

For a centre v choose an independent J in G among its F-neighbours and three
distinct leaves x,y,z in J. Let ε(i) be one if v,i have at least three common
G-neighbours and zero otherwise. Call their sum σ. Delete v, the leaves and
the neighbours of v outside J, at most k+7−|J| vertices. At each leaf i retain
a reserve among its neighbours outside the closed neighbourhood of v, with all
edges to the leaf nonlone. Delete other exterior neighbours and mark internal
reserve edges. Shared deletions count only once.

* For three marks (Core/Leaf, Triple, Assembly and AltEight), the exterior
  deletions at i plus ε(i) are at most d(i)−6. Each reserve has at most one
  edge and the last reserve can avoid a prescribed pair, so no marked triangle
  arises. When |J|+σ ≥ 7 this deletes at most
  k+7+3(k−3)−7 = 4k−9 vertices including the centre deletion.
* For five marks (Core/Leaf71, SupPlan, SupSelect, Adapt71 and Leaf71Finish),
  total exterior deletions plus σ are at most d(x)+d(y)+d(z)−19.
  The marks admit a local colouring on at most eight endpoints. This saves one
  further vertex and gives 4k−10 deletions under the same test. In the Lean
  proof the numbers 6 and 7 in Small are costs relative to degree 13.
  The actual deletion bound uses the degree of the individual leaf.

The residual selection plus the four removed vertices v,x,y,z is free by
the marks and the independence of J. Therefore, whenever the indicated
residual size is available, a counterexample must have |J|+σ ≤ 6.
Take (k,r) = (11,50) with three marks or (12,59) with five. This requires
n ≥ 50+44−9 = 85 or n ≥ 59+48−10 = 97, respectively.

For completeness, the contradiction from this star inequality uses the following
facts. Put q(e) equal to the number of F-triangles through an edge. Then q ≥ 2,
and F has at least as many triangles as edges. Otherwise a nonzero rational
edge vector with zero sum on each triangle would colour its nonzero entries by
sign, and minimality colours the zeros. At a link vertex of degree m ≥ 4, its
neighbours form an eligible J. The star inequality forces at least 2(m−3)
neighbours of degree two. Each degree-two vertex pays at most twice. Summation
gives the reverse triangle bound, so all charges are tight. Each triangle
through a q=2 edge has both other q values at least four. A q=m≥4 edge
thus has two disjoint groups of at least 2(m−3) triangles, one group at each
end with a q=2 edge. Hence m=4 and the only triples are 244 and 333.
Colour the 2 and 4 edges oppositely and use minimality on the 3 edges if
they form a proper subgraph. Consequently q=3 throughout. Every active link
is cubic of even order at least eight. At order at least ten, the ambient
triangle-free link has an independent four-set, violating the star inequality.
All links have order eight.

A cubic triangle-free link of order eight has a four-cycle by counting second
neighbours. In a minimal obstruction retaining its four spokes and requiring
alternating spoke colours, let e,t,s count edges, triangles and retained sides.
Three linear equations force alternate spoke weights. Impose zero triangle sums
except on the s triangles already protected. The sign argument, using minimality
with the alternation constraint if the spoke weights vanish, yields e ≤ t−s+3.
But each missing side accounts for two missing triangle incidences at the centre.
At each distinct initial vertex of a missing side, orienting around the cycle,
a nontrivial cut in its cubic eight-vertex link contributes at least three
incidences. For smaller cut sides of size 1,2,3,4 the minimum cut sizes are
3,4,5,4. The incidence total is 6(e−t). Thus 6(e−t)+6s ≥ 5(4−s)+6s > 18,
a contradiction. The rank and incidence proofs are in the New and Alt modules.
