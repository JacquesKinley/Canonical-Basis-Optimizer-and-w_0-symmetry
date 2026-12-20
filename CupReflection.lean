import Std

/-!
# Cup reflection computes evacuation in shape (3,2)

This file isolates the diagrammatic picture: scan the row labels to build
cups and rays, reflect that diagram, then read the reflected rows as a
tableau. This is a short, direct computation and makes the proposed action
of evacuation visible in the definitions.

`cupReflectionTable` computes the result for all five tableaux. Its
agreement with jeu de taquin is checked in
`Evacuation32-w-RayLemma.lean`, by `slidingAgreesWithCupReflection`.
That companion file also proves the finite ray criterion for adapted edges.
Neither file proves the reflection or ray lemma in general.
-/
namespace Evacuation32Cup

inductive Tableau where
  | t1 | t2 | t3 | t4 | t5
  deriving DecidableEq, Repr

open Tableau

def tableaux : List Tableau := [t1, t2, t3, t4, t5]

/-- The row-reading list of each of the five standard tableaux of shape (3,2). -/
def reading : Tableau → List Nat
  | t1 => [1, 3, 5, 2, 4]
  | t2 => [1, 2, 5, 3, 4]
  | t3 => [1, 3, 4, 2, 5]
  | t4 => [1, 2, 4, 3, 5]
  | t5 => [1, 2, 3, 4, 5]

/-- Labels paired by a cup, the unmatched top-row rays, and any bottom rays. -/
structure CupDiagram where
  cups : List (Nat × Nat)
  topRays : List Nat
  bottomRays : List Nat
  deriving DecidableEq, Repr

def labels : List Nat := [1, 2, 3, 4, 5]

def topRowLabels (t : Tableau) : List Nat :=
  (reading t).take 3

/--
Scan labels from left to right. A top-row label opens a cup; a bottom-row
label closes the most recently opened cup. The stack is kept in reverse
order, so its head is the next endpoint to pair.
-/
def scanCups (topLabels : List Nat) :
    List Nat → List Nat → List (Nat × Nat) → List Nat → CupDiagram
  | [], openCups, cups, bottomRays =>
      { cups := cups.reverse
        topRays := openCups.reverse
        bottomRays := bottomRays.reverse }
  | label :: remaining, openCups, cups, bottomRays =>
      if topLabels.contains label then
        scanCups topLabels remaining (label :: openCups) cups bottomRays
      else
        match openCups with
        | top :: stillOpen =>
            scanCups topLabels remaining stillOpen ((top, label) :: cups) bottomRays
        | [] =>
            scanCups topLabels remaining [] cups (label :: bottomRays)

/-- Construct the cup diagram associated with a tableau by the stack scan. -/
def cupDiagram (t : Tableau) : CupDiagram :=
  scanCups (topRowLabels t) labels [] [] []

/-- Reflect a label's position among the five labels. -/
def reflectLabel (label : Nat) : Nat :=
  6 - label

/--
Reflect positions and exchange the top/bottom endpoints of each cup.
Unmatched rays remain in their row. Reversing the cup list keeps the
reflected cups in left-to-right order.
-/
def reflectCupDiagram (diagram : CupDiagram) : CupDiagram :=
  { cups := (diagram.cups.reverse.map fun (top, bottom) =>
        (reflectLabel bottom, reflectLabel top))
    topRays := diagram.topRays.map reflectLabel
    bottomRays := diagram.bottomRays.map reflectLabel }

/-- Labels on the top row of a diagram are its top rays and top cup endpoints. -/
def diagramTopLabels (diagram : CupDiagram) : List Nat :=
  diagram.topRays ++ diagram.cups.map Prod.fst

/-- Recover the row-reading list, with top-row labels before bottom-row labels. -/
def readDiagram (diagram : CupDiagram) : List Nat :=
  let top := labels.filter (fun label => (diagramTopLabels diagram).contains label)
  let bottom := labels.filter (fun label => !(diagramTopLabels diagram).contains label)
  top ++ bottom

/--
The diagrammatic candidate for evacuation: form the cups, reflect them, and
read the resulting tableau. The result is a row-reading list, not a proof
that reflection gives evacuation for arbitrary shapes.
-/
def evacuationByReflection (t : Tableau) : List Nat :=
  readDiagram (reflectCupDiagram (cupDiagram t))

theorem cupDiagramReadsBack (t : Tableau) :
    readDiagram (cupDiagram t) = reading t := by
  cases t <;> decide

/-- Computed diagrammatic images, listed in the order `t1` through `t5`. -/
def reflectedReadings : List (Tableau × List Nat) :=
  tableaux.map (fun t => (t, evacuationByReflection t))

theorem cupReflectionTable :
    reflectedReadings =
      [(t1, reading t4), (t2, reading t5), (t3, reading t3),
       (t4, reading t1), (t5, reading t2)] := by
  decide

#eval reflectedReadings

end Evacuation32Cup
