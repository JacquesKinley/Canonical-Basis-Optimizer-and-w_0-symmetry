## Two ways to compute evacuation of SYT(3,2)

One can prove (as I do in my thesis) that evacuation of a tableau corresponds to flipping it's associated cup diagram by the vertical axis. Thus, [**Cup reflection**](Evacuation32/CupReflection.lean) gives the geometric picture. Scan labels 1 through 5, pairing each bottom-row label with the most recent unmatched top-row label. Reflect the diagram by sending each label $i$ to $6-i$, then read off the rows. The theorem `cupReflectionTable` records the five results.

[**Sliding and rays**](Evacuation32/SlidingAndRays.lean) computes evacuation by repeated jeu de taquin slides. The theorem `slidingEvacuationTable` gives the same five results. The two files are independent. Within the sliding file, `slidingAgreesWithCupReflection` checks the output against a compact encoding of reflection.

## From edges to connected components

A weak edge swaps consecutive labels $i$ and $i+1$. It is evacuation-adapted if its evacuated endpoints are related by the swap indexed by $5-i$.

- `rayCriterion32` shows that a weak edge is adapted exactly when its endpoints have the same ray.
- `reachIffSameRays` extends this criterion to paths. In particular, equal rays guarantee that a path exists.
- `diagrammaticComponents` lists the three components shown above.

These results cover all five standard tableaux of shape (3,2). The general reflection rule for other shapes is outside the scope of this example. 

The goal is to in the future provide a Lean-certified proof of the reflection Lemma and the ray preservation Lemma, which would offer insight into to what extent we can make diagrammatic reasoning visible in a proof assistant like Lean.
