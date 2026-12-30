module
public import Geometry.ChosenHomotopyCategory
public import Geometry.ExactLocalization
public import WeakUnits.LocalizedTargetWords

@[expose] public section

/-! # Strict representatives of arrows in every quasicategorical localization -/
namespace WeakUnits.Geometry.Localization.Targets
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative)
open Rezk.Kan
open Joyal.Marked (IsLocalization)
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]
    {X : SSet.{1}} {i : original C ⟶ X} {A B : Base C}
/-- A target allowing extensions along weak maps is enough.
Neither object needs to come from a specified replacement functor. -/
theorem represents (h : IsLocalization (marked C) i)
    (t : Relative.LocalTarget C B.val)
    (a : (chosenHo i).obj A ⟶ (chosenHo i).obj B) :
    ∃ f : A ⟶ B, (chosenHo i).map f = a := by
  let _ := chosen_equivalence h
  revert a
  rw [← chosen_factor h]
  intro a
  let p := (chosenWords h).preimage
    (X := (includeWords C).obj A) (Y := (includeWords C).obj B) a
  obtain ⟨f,e⟩ := Relative.LocalTarget.represents t (x := A.val) p
  refine ⟨f,?_⟩
  exact (congrArg (fun k : (includeWords C).obj A ⟶ (includeWords C).obj B =>
    (chosenWords h).map k) e).trans ((chosenWords h).map_preimage _)

theorem realize_iso (h : IsLocalization (marked C) i)
    (s : Relative.Saturated C) (t : Relative.LocalTarget C B.val)
    (e : (chosenHo i).obj A ≅ (chosenHo i).obj B) :
    ∃ f : A ⟶ B, weak C f ∧ (chosenHo i).map f = e.hom := by
  obtain ⟨f,k⟩ := represents h t e.hom
  have v : IsIso ((chosenHo i).map f) := k.symm ▸ e.isIso_hom
  rw [← chosen_factor h,Functor.comp_map] at v
  let _ := chosen_equivalence h
  exact ⟨f,s f ((iso_word f).mpr (isIso_of_reflects_iso _ (chosenWords h))),k⟩

theorem iso_iff (h : IsLocalization (marked C) i)
    (s : Relative.Saturated C) (t : Relative.LocalTarget C B.val) :
    Nonempty ((chosenHo i).obj A ≅ (chosenHo i).obj B) ↔
      ∃ f : A ⟶ B, weak C f := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f,v,_⟩ := realize_iso h s t e
    exact ⟨f,v⟩
  rintro ⟨f,w⟩
  have := chosenHo_inverts h f w
  exact ⟨asIso ((chosenHo i).map f)⟩

end
end WeakUnits.Geometry.Localization.Targets
