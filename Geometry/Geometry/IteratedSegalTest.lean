module
public import Geometry.IteratedSpineMap
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section

/-! # The Segal test is invariant under a strict change of the preceding relative category -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n m : ℕ} {C D : Type 1} [Category.{0} C] [Category.{0} D]
def Segal (W : MorphismProperty C) (U : SimplicialObject C) : Prop :=
  ∀ m, ∃ S : Strings U m, ∃ k : IsLimit S, W (k.lift (cone U m))

def Detects (F : C ⥤ D) (W : MorphismProperty C) (V : MorphismProperty D) : Prop :=
  ∀ {a b} (f : a ⟶ b), V (F.map f) ↔ W f

variable {F : C ⥤ D} {W : MorphismProperty C} {V : MorphismProperty D}

theorem Detects.back [F.IsIso] (p : Detects F W V) :
    Detects F.strictInv V W := by
  intro a b f
  have h : F.strictInv ⋙ F = 𝟭 D := F.asIsomorphism.counit_eq
  exact (p _).symm.trans (Iff.of_eq (congrArg (fun G : D ⥤ D => V (G.map f)) h))

theorem Segal.apply [F.IsEquivalence] (p : Detects F W V)
    {U : SimplicialObject C} (h : Segal W U) : Segal V (U ⋙ F) := by
  intro m
  obtain ⟨S,k,a⟩ := h m
  refine ⟨_,appliedLimit F S k,?_⟩
  rw [appliedLift]
  exact (p _).mpr a

theorem segal_iff [F.IsIso] (p : Detects F W V) (U : SimplicialObject C) :
    Segal W U ↔ Segal V (U ⋙ F) := by
  refine ⟨Segal.apply p,fun h => ?_⟩
  have b : Segal W (U ⋙ (F ⋙ F.strictInv)) := Segal.apply p.back h
  have t : F ⋙ F.strictInv = 𝟭 C := F.asIsomorphism.unit_eq.symm
  rw [t] at b
  exact b

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
