# Tableau evacuation in Lean 4

What determines whether two standard Young tableaux of shape (3,2) are connected by evacuation-adapted moves? For these five tableaux, one label suffices. Two tableaux are connected exactly when their cup diagrams have the same unmatched label, called the **ray**.

| Ray | Connected component | Images under evacuation, in order |
|---|---|---|
| 5 | t1, t2 | t4, t5 |
| 3 | t3 | t3 |
| 1 | t4, t5 | t1, t2 |

## Two ways to compute evacuation

[**Cup reflection**](Evacuation32/CupReflection.lean) gives the geometric picture. Scan labels 1 through 5, pairing each bottom-row label with the most recent unmatched top-row label. Reflect the diagram by sending each label $i$ to $6-i$, then read off the rows. The theorem `cupReflectionTable` records the five results.

[**Sliding and rays**](Evacuation32/SlidingAndRays.lean) computes evacuation by repeated jeu de taquin slides. The theorem `slidingEvacuationTable` gives the same five results. The two files are independent. Within the sliding file, `slidingAgreesWithCupReflection` checks the output against a compact encoding of reflection.

## From edges to connected components

A weak edge swaps consecutive labels $i$ and $i+1$. It is evacuation-adapted if its evacuated endpoints are related by the swap indexed by $5-i$.

- `rayCriterion32` shows that a weak edge is adapted exactly when its endpoints have the same ray.
- `reachIffSameRays` extends this criterion to paths. In particular, equal rays guarantee that a path exists.
- `diagrammaticComponents` lists the three components shown above.

These results cover all five standard tableaux of shape (3,2). The general reflection rule for other shapes is outside the scope of this example.

## Check the files

With Lean 4 installed, run these commands from the repository root. Both files use only libraries bundled with Lean.

```sh
lean Evacuation32/CupReflection.lean
lean Evacuation32/SlidingAndRays.lean
```
