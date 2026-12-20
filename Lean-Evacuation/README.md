## Two ways to compute evacuation for standard Young tableaux of shape (3,2)

In my thesis, I prove that evacuating a two-row tableau corresponds to reflecting its associated cup diagram across the vertical axis. [**Cup reflection**](https://github.com/JacquesKinley/Canonical-Basis-Optimizer-and-w_0-symmetry/blob/main/Lean-Evacuation/Evacuation32/CupReflection.lean) implements this diagrammatic construction. Scan the labels from 1 to 5, pairing each bottom-row label with the most recent unmatched top-row label. Reflect the diagram by sending each label `i` to `6 - i`, then read off the rows of the resulting tableau. The theorem `cupReflectionTable` records the five results.

[**Sliding and rays**](https://github.com/JacquesKinley/Canonical-Basis-Optimizer-and-w_0-symmetry/blob/main/Lean-Evacuation/Evacuation32/SlidingAndRays.lean) computes evacuation by repeated jeu de taquin slides. The theorem `slidingEvacuationTable` gives the same five results. The two files are independent: within the sliding file, `slidingAgreesWithCupReflection` compares the sliding computation with a compact encoding of cup reflection.

In my master’s thesis, I prove the ray-preservation lemma: a weak Bruhat edge between two-row tableaux is evacuation-adapted if and only if the associated cup diagrams have the same set of unmatched ray positions. In [**Sliding and rays**](https://github.com/JacquesKinley/Canonical-Basis-Optimizer-and-w_0-symmetry/blob/main/Lean-Evacuation/Evacuation32/SlidingAndRays.lean), `rayCriterion32` formalises the lemma for shape (3,2), where each cup diagram has just one unmatched ray in possibly distinct locations.

## From edges to connected components

A weak edge swaps consecutive labels $i$ and $i+1$. It is evacuation-adapted if its evacuated endpoints are related by the swap indexed by $5-i$.

- `rayCriterion32` shows that a weak Bruhat edge is adapted exactly when each associated cup diagram has the same set of unmatched ray positions.
- `reachIffSameRays` extends this criterion to paths. In particular, equal rays guarantee that a path exists.
- `diagrammaticComponents` lists the three components shown above.

These results cover all five standard tableaux of shape (3,2). The general reflection rule for other shapes is outside the scope of this example. 

The goal is to in the future provide a Lean-certified proof of the reflection Lemma and the ray preservation Lemma, which would offer insight into to what extent we can make diagrammatic reasoning visible in a proof assistant like Lean.
