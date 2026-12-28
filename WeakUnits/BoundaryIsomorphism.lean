module
public import WeakUnits.CoverageForcesMarking

@[expose] public section

/-! # The marked and unrestricted boundary-test subspaces are strictly isomorphic -/

namespace WeakUnits.Rezk.Kan.Enriched.Labels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Cells Cells.Native
open Cells.Native.Recognition.Rectangular (maps single Covered)
noncomputable section
variable {n : Nat} (A : Globular n) {T : Pre (theta n)}

open Tamsamani (Hom atVertex)
open Select (part)
open Recognition.Rectangular (CoherentLabel)

variable (k : Outer.CompleteSegal T) (t : Rect.Multi.Top T)

abbrev passing := (part (allTests A k)).obj
abbrev passingMarked := (part (boundary A k)).obj

def forget : Hom (passingMarked A k) (passing A k) where
  app z := ⟨z.val.val,z.property⟩
  nat _ _ _ := rfl

def restore (t : Rect.Multi.Top T) : Hom (passing A k) (passingMarked A k) where
  app z := ⟨⟨z.val,marked A k t _ z.property⟩,z.property⟩
  nat _ _ _ := rfl

theorem restore_forget : (restore A k t).comp (forget A k) = Hom.id _ := rfl

theorem forget_restore : (forget A k).comp (restore A k t) = Hom.id _ := rfl

include t in
theorem forget_equivalence : Invertible (forget A k) :=
  ⟨restore A k t,.refl _,.refl _⟩

theorem commuting :
    (forget A k).comp (incl (part (allTests A k))) =
      (incl (part (boundary A k))).comp (forgetRect A T) := rfl

theorem passing_kan : Fibrant (passing A k) :=
  Closed.fibrant (V := part (allTests A k)) (Select.closed _) (unmarked_kan A k)

include t in
theorem recursive_of_simplex {m : Nat} (z : (passing A k).pt () m) : A.Recursive :=
  (Recognition.Rectangular.lemma_8_1 A k t (atVertex (unmarked A T) 0 z.val) z.property).1

end
end WeakUnits.Rezk.Kan.Enriched.Labels
