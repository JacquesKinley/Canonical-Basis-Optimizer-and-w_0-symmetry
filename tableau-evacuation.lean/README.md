# Evacuation, w0 symmetry, and cup diagrams

This note accompanies:

* `Evacuation32-w-RayLemma.lean`
* `Evacuation32-w-ReflectionLemma.lean`

Both files study standard tableaux of shape (3,2), so there are five labels.
They present two complementary ways to understand evacuation.

## The sliding computation

In `Evacuation32-w-RayLemma.lean`, `cornerSlide`, `slide`, and
`evacuateAux` implement the local jeu de taquin procedure. The code represents
a tableau as a board, removes the current 1, moves a hole through the board,
and repeats. This is a concrete way to calculate the answer:
each step says exactly what happens to the entries.

The trade-off is that the local mechanics do not immediately explain the
global pattern. To understand why certain tableaux or edges behave alike,
one has to inspect more than the sequence of slides.

## The diagrammatic computation

In `Evacuation32-w-ReflectionLemma.lean`, `scanCups` matches a bottom label
with the most recently unmatched top label. The remaining top labels are
rays. `reflectCupDiagram` reverses the positions and switches the endpoints
of each cup; `readDiagram` turns the reflected picture back into a tableau.
Thus the evacuation candidate is described by one global geometric operation
instead of a sequence of hole moves.

The finite calculation `cupReflectionTable` gives the same five outputs as
sliding. In the ray-lemma file, `slidingAgreesWithCupReflection` explicitly
checks the agreement between the sliding output and its compact
cup-reflection encoding.

## Why the structural lemmas matter

The diagram is useful for more than computing five answers. Its unmatched
rays provide a compact invariant:

* `rayCriterion32` proves that, for a weak edge in this example, the edge is
  evacuation-adapted exactly when its endpoints have the same ray list.
* `reachIffSameRays` identifies connected components of the adapted graph
  with equality of ray lists; `diagrammaticComponents` displays those
  components.

This changes the mathematical explanation from “these particular slides
produce this table” to “a simple diagrammatic feature controls adaptedness
and connectivity.” That is the structural payoff: the cup picture exposes
which distinctions matter in the graph and which tableaux belong together.

## Which approach is easier to code?

For computing evacuation in this small example, the diagrammatic version is
more direct: scan with a stack, reflect cups and rays, then read the rows.
The sliding version needs board updates, hole movement, a termination bound,
and repeated deletion. Although sliding makes the algorithmic definition explicit;
the diagram makes the pattern and its structural consequences easier to
see. 

Proving the diagrammatic rule (ray position or reflection lemma) is a separate
task that will be in the future* Lean certified by another file (not just for 
the 32 example) that will be completed in the future.
