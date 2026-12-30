module
public import Geometry.TestingAllArrows
public import Geometry.ImageOnAllVertices
public import Geometry.ExactImageArrows

@[expose] public section

/-! # A specified isomorphism between complete models has a strict weak representative -/
namespace WeakUnits.Geometry.Localization.StrictTest
open CategoryTheory Opposite Categories
open scoped Simplicial WeakUnits.Geometry.Sites
open Ordinary (Relative RelFun)
open Joyal.Marked (IsLocalization)
open Joyal.Image (Linked)
noncomputable section
variable {I : Theta.Cat} (P : Sites.Presented I)
    {Y : SSet.{1}} {j : original (Sites.models P.models) ⟶ Y}
    {A B : Base (Sites.models P.models)}
theorem full_choice (a : IsLocalization (marked (Sites.models P.models)) j) :
    (chosenHo j).Full := by
  let _ := full_models P
  let _ := chosen_equivalence a
  rw [← chosen_factor a]
  infer_instance

theorem representative (a : IsLocalization (marked (Sites.models P.models)) j)
    (e : (chosenHo j).obj A ≅ (chosenHo j).obj B) :
    ∃ f : A ⟶ B, weak (Sites.models P.models) f ∧ (chosenHo j).map f = e.hom := by
  let _ := full_choice P a
  obtain ⟨f,v⟩ := (chosenHo j).map_surjective e.hom
  exact ⟨f,((exact_marks (saturated_presheaves P.agrees)).chosen a f).mpr
    (v.symm ▸ e.isIso_hom),v⟩

theorem linked_iff (a : IsLocalization (marked (Sites.models P.models)) j) :
    Linked (X := Y) (j.app _ (nerveEquiv.symm A)) (j.app _ (nerveEquiv.symm B)) ↔
      ∃ f : A ⟶ B, weak (Sites.models P.models) f := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f,w,_⟩ := representative P a (A := A) (B := B) e
    exact ⟨f,w⟩
  rintro ⟨f,w⟩
  have v : IsIso ((chosenHo j).map f) := chosenHo_inverts a f w
  exact ⟨@asIso _ _ _ _ _ v⟩

end
end WeakUnits.Geometry.Localization.StrictTest
