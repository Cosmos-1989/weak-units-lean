module
public import Geometry.EquivalenceSubcomplex
public import WeakUnits.LabelKanSpaces

@[expose] public section

/-! # A pullback of Kan complexes computing the full equivalence space by boundary tests -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post


open Cells Cells.Native
open Sites (Mapping component)
open Sites.Presented (topTheta)
open Multi.Global (completedInput truncatedGrid)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global
open SSet (π₀ mapπ₀)
open Large (raiseComponents)

namespace StrictLabels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Enriched (asSpace)
open Enriched.Labels (valid positive pureSite rectangles)
open SegalFibre (Detected detect)
variable (A B : Globular.Model 4)

open Enriched.Labels (markedRect boundary)
open Select (Test)

abbrev boundaryTest := Selected.raise (boundary A.val (T := target B) (B.val.complete .unit))

abbrev rectComplex := Large.lifted (markedRect A.val (target B))

def covered : (rectComplex A B).Subcomplex := Selected.sub (boundaryTest A B)

abbrev good := (covered A B : SSet)

def compareRect : HomSpace (C := Globular.source 4) A B ⟶ rectComplex A B :=
  liftMap A B (toRect A B)

theorem covered_kan : SSet.KanComplex (good A B) :=
  Selected.kan (boundaryTest A B) (Basis.up_fibrant
    (Enriched.Labels.rect_kan (marks A) (T := target B) (B.val.complete .unit)))

theorem covered_full : covered A B =
    Joyal.full (X := rectComplex A B)
      (fun z => Recognition.Rectangular.Covered
        (Recognition.Rectangular.single (T := A.val) (X := target B) z.down.val)) :=
  Selected.full (boundaryTest A B)

abbrev srcTest := isoTest (C := Globular.source 4) A B
abbrev raised := (toRect A B).comp (TupleFrame.enter _)

theorem agrees (x) :
    (srcTest A B).holds x ↔ (boundaryTest A B).holds ((raised A B).app x) :=
  boundary_criterion (A := A) (B := B) x

def compareEquiv : EquivSpace (C := Globular.source 4) A B ⟶ good A B :=
  Selected.map _ _ (raised A B) (agrees A B)

theorem pullback :
    IsPullback (equivalences (C := Globular.source 4) A B).ι (compareEquiv A B)
      (compareRect A B) (covered A B).ι :=
  Selected.isPullback _ _ _ (agrees A B)

theorem detected_equivalences : Detected (compareEquiv A B) :=
  Selected.detected _ _ _ (agrees A B)
    ((comparisons A B).2.2.2.comp (Basis.up_invertible _))

end StrictLabels
end
end WeakUnits.Geometry.Localization
