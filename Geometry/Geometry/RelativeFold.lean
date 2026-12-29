module
public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

@[expose] public section

/-! # A relative cylinder by factoring the fold of a pushout -/
namespace WeakUnits.Geometry.FibrantBaseChange
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty (factorizationData)
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {A B E F D : C} (i : A ⟶ B)

def fold : pushout i i ⟶ B :=
  pushout.desc (𝟙 B) (𝟙 B) rfl

abbrev data := factorizationData (cofibrations C) (trivialFibrations C) (fold i)
abbrev cylinder := (data i).Z
abbrev start : B ⟶ cylinder i := pushout.inl i i ≫ (data i).i
abbrev finish : B ⟶ cylinder i := pushout.inr i i ≫ (data i).i

theorem start_proj : start i ≫ (data i).p = 𝟙 B := by
  rw [start,Category.assoc,(data i).fac,fold,pushout.inl_desc]

theorem finish_proj : finish i ≫ (data i).p = 𝟙 B := by
  rw [finish,Category.assoc,(data i).fac,fold,pushout.inr_desc]

theorem stationary : i ≫ start i = i ≫ finish i := by
  rw [start,finish,← Category.assoc,← Category.assoc,pushout.condition]

theorem endpoints (h : Cofibration i) :
    Cofibration (start i) ∧ WeakEquivalence (start i) ∧ WeakEquivalence (finish i) := by
  have : Cofibration (data i).i := (cofibration_iff _).mpr (data i).hi
  have : WeakEquivalence (data i).p := ((mem_trivialFibrations_iff _).mp (data i).hp).2
  exact ⟨by unfold start; infer_instance,weakEquivalence_of_postcomp_of_fac (start_proj i),
    weakEquivalence_of_postcomp_of_fac (finish_proj i)⟩

theorem retract (s : B ⟶ A) (h : i ≫ s = 𝟙 A) (k : WeakEquivalence (s ≫ i)) :
    WeakEquivalence i := by
  have w : RetractArrow i (s ≫ i) :=
    { i := Arrow.homMk i (𝟙 B) (by simp [← Category.assoc,h])
      r := Arrow.homMk s (𝟙 B)
      retract := by ext <;> simp [h] }
  exact (weakEquivalence_iff _).mpr (MorphismProperty.of_retract w
    ((weakEquivalence_iff _).mp k))

end
end WeakUnits.Geometry.FibrantBaseChange
