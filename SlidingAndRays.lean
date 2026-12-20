import Std
import Lean.Elab.Tactic.Omega

/-!
# Evacuation, rays, and adapted edges in shape (3,2)

This file puts two descriptions of evacuation side by side:

* **Sliding:** remove the smallest entry, move the hole by jeu de taquin, and
  repeat. This is the direct, operational computation.
* **Cup diagrams:** match top and bottom labels and record the unmatched top
  rays. Reflecting the diagram predicts the evacuated tableau. The theorem
  `slidingAgreesWithCupReflection` checks this prediction against sliding.

The ray lemma then says that, for a weak edge in this finite example, being
evacuation-adapted is equivalent to having the same unmatched rays. The
component calculations show how this local criterion groups the tableaux.
All these checks are specific to shape (3,2); they are not a proof of the
general two-row ray lemma.
-/
namespace Evacuation32

inductive Tableau where
  | t1 | t2 | t3 | t4 | t5
  deriving DecidableEq, Repr

open Tableau

-- Keep these finite checks independent of native compilation.
set_option maxHeartbeats 1000000

def vertices : List Tableau := [t1, t2, t3, t4, t5]

abbrev Cell := Nat × Nat
abbrev Board := List (Cell × Nat)

-- (0,0) through (0,2) form the top row.
def cells : List Cell := [(0,0), (0,1), (0,2), (1,0), (1,1)]

def reading : Tableau → List Nat
  | t1 => [1,3,5,2,4]
  | t2 => [1,2,5,3,4]
  | t3 => [1,3,4,2,5]
  | t4 => [1,2,4,3,5]
  | t5 => [1,2,3,4,5]

def board (t : Tableau) : Board := cells.zip (reading t)

def entry (b : Board) (p : Cell) : Option Nat :=
  (b.find? (fun e => e.1 == p)).map Prod.snd

def eraseCell (b : Board) (p : Cell) : Board :=
  b.filter (fun e => !(e.1 == p))

def cornerSlide (b : Board) (hole : Cell) : Option (Cell × Nat) :=
  let east := (hole.1, hole.2 + 1)
  let south := (hole.1 + 1, hole.2)
  match entry b east, entry b south with
  | some x, some y => if x < y then some (east,x) else some (south,y)
  | some x, none => some (east,x)
  | none, some y => some (south,y)
  | none, none => none

-- Fill the hole with the smaller available neighbour; return the terminal hole.
def slide : Nat → Board → Cell → Board × Cell
  | 0, b, hole => (b, hole)
  | fuel+1, b, hole =>
      match cornerSlide b hole with
      | none => (b, hole)
      | some (next,x) => slide fuel ((hole,x) :: eraseCell b next) next

def subtractOne (b : Board) : Board := b.map (fun e => (e.1,e.2 - 1))

-- Remove the current 1, slide to an outer corner, record the largest
-- remaining output label, decrement the active entries, and repeat.
def evacuateAux : Nat → Board → Board
  | 0, _ => []
  | n+1, b =>
      match b.find? (fun e => e.2 == 1) with
      | none => []
      | some (start,_) =>
          let (rest, finish) := slide 5 (eraseCell b start) start
          (finish,n+1) :: evacuateAux n (subtractOne rest)

/-- Compute evacuation by repeatedly removing 1 and sliding the hole outward. -/
def evacBoard (t : Tableau) : Board := evacuateAux 5 (board t)

def readBoard (b : Board) : List Nat :=
  cells.map (fun p => (entry b p).getD 0)

def evacuationPairs : List (Tableau × List Nat) :=
  vertices.map (fun t => (t, readBoard (evacBoard t)))

theorem slidingEvacuationTable :
    evacuationPairs =
      [(t1, reading t4), (t2, reading t5), (t3, reading t3),
       (t4, reading t1), (t5, reading t2)] := by decide

-- Independent check that these are exactly the standard fillings.
def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (insertEverywhere x ys).map (fun zs => y::zs)

def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (permutations xs).flatMap (insertEverywhere x)

def isStandard32 : List Nat → Bool
  | [a,b,c,d,e] => decide (a < b ∧ b < c ∧ d < e ∧ a < d ∧ b < e)
  | _ => false

def standardFillings : List (List Nat) :=
  (permutations [1,2,3,4,5]).filter isStandard32

theorem exactlyFiveStandardFillings :
    standardFillings.length = 5 ∧
      (vertices.map reading).all (fun w => standardFillings.contains w) = true ∧
      (standardFillings.all (fun w => (vertices.map reading).contains w)) = true := by
  decide

def swapLabels (i x : Nat) : Nat :=
  if x == i then i+1 else if x == i+1 then i else x

-- A labelled edge swaps the labels i and i+1, not their positions in a list.
def labelled (i : Nat) (u v : List Nat) : Bool :=
  decide (1 ≤ i ∧ i < 5) && (u.map (swapLabels i) == v)

def adaptedAt (i : Nat) (u v : Tableau) : Bool :=
  labelled i (reading u) (reading v) &&
    labelled (5-i) (readBoard (evacBoard u)) (readBoard (evacBoard v))

def generators : List Nat := [1,2,3,4]

-- Canonical orientation from the lower-index to the higher-index vertex.
def unorderedPairs (xs : List Tableau) : List (Tableau × Tableau) :=
  match xs with
  | [] => []
  | x::ys => ys.map (fun y => (x,y)) ++ unorderedPairs ys

def allLabelledPairs : List (Tableau × Tableau × Nat) :=
  (unorderedPairs vertices).flatMap (fun (u,v) =>
    generators.map (fun i => (u,v,i)))

def weakEdges : List (Tableau × Tableau × Nat) :=
  allLabelledPairs.filter (fun (u,v,i) => labelled i (reading u) (reading v))

def adaptedEdges : List (Tableau × Tableau × Nat) :=
  allLabelledPairs.filter (fun (u,v,i) => adaptedAt i u v)

theorem weakEdgeList :
    weakEdges = [(t1,t2,2), (t1,t3,4), (t2,t4,4), (t3,t4,2), (t4,t5,3)] := by
  decide

theorem adaptedEdgeList :
    adaptedEdges = [(t1,t2,2), (t4,t5,3)] := by decide

-- Regression test: the image of the s₂-edge t₄--t₃ has label s₄,
-- rather than the required s₃. Mere adjacency is not enough.
theorem wrongReflectedLabel :
    labelled 2 (reading t4) (reading t3) = true ∧
    labelled 4 (readBoard (evacBoard t4)) (readBoard (evacBoard t3)) = true ∧
    adaptedAt 2 t4 t3 = false := by decide

/--
Scan labels from left to right: top labels open cups and bottom labels close
the latest open cup. The labels left on the stack are the unmatched rays.
-/
def rays (t : Tableau) : List Nat :=
  let top := (reading t).take 3
  (([1,2,3,4,5] : List Nat).foldl (fun stack i =>
    if top.contains i then i :: stack else stack.drop 1) []).reverse

theorem rayTable :
    vertices.map rays = [[5], [5], [3], [1], [1]] := by decide


/--
Encode the reflected cup diagram as a row-membership word. Positions are
reversed; matched endpoints switch rows, while unmatched rays stay in the top
row. `true` means that the label is in the top row.
-/
def reflectedCupWord (t : Tableau) : List Bool :=
  ([5,4,3,2,1] : List Nat).map (fun i =>
    (rays t).contains i || !((reading t).take 3).contains i)

def rowWord (b : Board) : List Bool :=
  let top := (readBoard b).take 3
  ([1,2,3,4,5] : List Nat).map (fun i => top.contains i)

/-- The cup-diagram prediction agrees with the output of the sliding algorithm. -/
theorem slidingAgreesWithCupReflection (t : Tableau) :
    rowWord (evacBoard t) = reflectedCupWord t := by
  cases t <;> decide

/--
Finite ray lemma for shape (3,2): for a weak edge, adaptedness is exactly
equality of the unmatched-ray lists.
-/
theorem rayCriterion32 (u v : Tableau) (i : Nat)
    (hi₁ : 1 ≤ i) (hi₂ : i < 5) :
    labelled i (reading u) (reading v) = true →
      adaptedAt i u v = (rays u == rays v) := by
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with h | h | h | h <;> subst i <;> cases u <;> cases v <;> decide

-- Reachability in the spanning subgraph. Its vertex set includes t3.
def edge (a b : Tableau) : Prop :=
  (generators.any (fun i => adaptedAt i a b)) = true

instance (a b : Tableau) : Decidable (edge a b) := by
  unfold edge
  infer_instance

inductive Reach : Tableau → Tableau → Prop where
  | refl (t : Tableau) : Reach t t
  | step {a b : Tableau} : edge a b → Reach a b
  | symm {a b : Tableau} : Reach a b → Reach b a
  | trans {a b c : Tableau} : Reach a b → Reach b c → Reach a c

def rep : Tableau → Tableau
  | t1 | t2 => t1
  | t3 => t3
  | t4 | t5 => t4

theorem edgePreservesRep (u v : Tableau) : edge u v → rep u = rep v := by
  cases u <;> cases v <;> decide

theorem reachPreservesRep {u v : Tableau} (path : Reach u v) : rep u = rep v := by
  induction path with
  | refl => rfl
  | step h => exact edgePreservesRep _ _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem toRep (u : Tableau) : Reach u (rep u) := by
  cases u with
  | t1 => exact Reach.refl _
  | t2 => exact Reach.step (by decide)
  | t3 => exact Reach.refl _
  | t4 => exact Reach.refl _
  | t5 => exact Reach.step (by decide)

theorem reachIffSameRep (u v : Tableau) : Reach u v ↔ rep u = rep v := by
  constructor
  · exact reachPreservesRep
  · intro h
    have second : Reach (rep u) v := by
      rw [h]
      exact Reach.symm (toRep v)
    exact Reach.trans (toRep u) second

def components : List (List Tableau) :=
  ((vertices.map rep).eraseDups).map (fun r => vertices.filter (fun t => rep t == r))

theorem exactlyThreeComponents :
    components = [[t1,t2],[t3],[t4,t5]] := by decide

theorem sameRepIffSameRays (u v : Tableau) : rep u = rep v ↔ rays u = rays v := by
  cases u <;> cases v <;> decide

theorem reachIffSameRays (u v : Tableau) : Reach u v ↔ rays u = rays v :=
  (reachIffSameRep u v).trans (sameRepIffSameRays u v)

-- The diagrammatic route groups vertices directly by their unmatched ray.
def rayComponents : List (List Tableau) :=
  ((vertices.map rays).eraseDups).map (fun r => vertices.filter (fun t => rays t == r))

theorem diagrammaticComponents : rayComponents = [[t1,t2],[t3],[t4,t5]] := by decide

#print axioms slidingEvacuationTable
#print axioms rayCriterion32
#print axioms reachIffSameRep
#print axioms exactlyThreeComponents
#print axioms diagrammaticComponents

end Evacuation32
