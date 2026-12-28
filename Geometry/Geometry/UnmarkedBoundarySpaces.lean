module
public import Geometry.OriginalBoundaries
public import Geometry.RaisedSubspaces

@[expose] public section

/-! # Computing the localized equivalence space using only the boundary tests -/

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

open Enriched.Labels (boundary allTests condition unmarked forgetRect)
open Select (part)
open Recognition.Rectangular (Covered CoherentLabel single)

abbrev rawRect := Large.lifted (unmarked A.val (target B))

abbrev rawTest := Selected.raise (allTests A.val (T := target B) (B.val.complete .unit))

def tests : (rawRect A B).Subcomplex := Selected.sub (rawTest A B)

theorem tests_full : tests A B =
    Joyal.full (X := rawRect A B)
      (fun z => Covered (single (T := A.val) (X := target B) z.down)) :=
  Selected.full (rawTest A B)

theorem tests_kan : SSet.KanComplex (tests A B : SSet) :=
  Selected.kan (rawTest A B)
    (Basis.up_fibrant (Enriched.Labels.unmarked_kan A.val (B.val.complete .unit)))

abbrev dropMarks :=
  Selected.act (boundary A.val (T := target B) (B.val.complete .unit))
    (allTests A.val (B.val.complete .unit)) (Enriched.Labels.forget A.val _)

def erase : good A B ≅ (tests A B : SSet) :=
  Selected.change _ _ (Enriched.Labels.forget A.val (T := target B) (B.val.complete .unit))
    (Enriched.Labels.restore A.val _ (Globular.top B))
    (Enriched.Labels.forget_restore _ _ _) (Enriched.Labels.restore_forget _ _ _)

def evaluate : HomSpace (C := Globular.source 4) A B ⟶ rawRect A B :=
  liftMap A B ((toRect A B).comp (forgetRect A.val (target B)))

def evaluateEquiv : EquivSpace (C := Globular.source 4) A B ⟶ (tests A B : SSet) :=
  compareEquiv A B ≫ (erase A B).hom

theorem pullback_tests :
    IsPullback (equivalences (C := Globular.source 4) A B).ι (evaluateEquiv A B)
      (evaluate A B) (tests A B).ι :=
  Selected.isPullback (srcTest A B) (rawTest A B)
    (((toRect A B).comp (forgetRect A.val (target B))).comp (TupleFrame.enter _))
      (fun z => boundary_criterion (A := A) (B := B) z)

theorem detected_tests : Detected (evaluateEquiv A B) := by
  have a := Select.restrict_equiv (srcTest A B) (boundaryTest A B) (raised A B)
    (agrees A B) ((comparisons A B).2.2.2.comp (Basis.up_invertible _))
  have d : Invertible (dropMarks A B) :=
    Selected.act_equiv _ _ (Enriched.Labels.forget_equivalence A.val (B.val.complete .unit)
      (Globular.top B))
  exact detect (a.comp d)

end StrictLabels
end
end WeakUnits.Geometry.Localization
