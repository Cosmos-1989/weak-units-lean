module
public import Geometry.OppositeNerve
public import Geometry.EquivalentLocalization

@[expose] public section

/-! # Comparison of the opposite localization with the localization of the opposite category -/
namespace WeakUnits.Geometry.Joyal.Reversal
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related atBit interval)
variable {X Y Z T : SSet.{u}} {n : ℕ}
open CategoryTheory (ComposableArrows)
variable {C : Type 1} [Category.{0} C]
open Marked (IsLocalization Inverts ExtensionTest)
theorem pre_iso {W : X _⦋1⦌ → Prop} {i : X ⟶ Y} (a : IsLocalization W i) (e : Z ≅ X) :
    IsLocalization (fun x => W (e.hom.app _ x)) (e.hom ≫ i) := by
  refine Marked.localization_iff.mpr ⟨a.target,fun x d => a.arrows _ d,?_,?_⟩
  · intro T _ f h
    have k : Inverts W (e.inv ≫ f) := by
      intro x v
      have p : e.hom.app _ (e.inv.app _ x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) x
      exact h (e.inv.app _ x) ((congrArg W p).mpr v)
    obtain ⟨g,r⟩ := a.factor k
    refine ⟨g,?_⟩
    have t := related_pre r e.hom
    rwa [Iso.hom_inv_id_assoc,← Category.assoc] at t
  intro T _ f g r
  apply a.uniqueness
  have h := related_pre r e.inv
  rwa [Category.assoc e.hom,Category.assoc e.hom,Iso.inv_hom_id_assoc,Iso.inv_hom_id_assoc] at h

variable {A B : SSet.{1}} {V : MorphismProperty C} {p : nerve C ⟶ A}

def oppositeUnit (p : nerve C ⟶ A) : nerve Cᵒᵖ ⟶ A.op :=
  (nerveIso C).hom ≫ opFunctor.map p

theorem nerve_localizes (a : IsLocalization (Nerves.mark V) p) :
    IsLocalization (Nerves.mark V.op) (oppositeUnit p) :=
  pre_iso (opposite a) (nerveIso C)

theorem nerve_test (a : ExtensionTest (Nerves.mark V) p) :
    ExtensionTest (Nerves.mark V.op) (oppositeUnit p) :=
  (opposite_test a).preIso (nerveIso C)

theorem comparison (a : IsLocalization (Nerves.mark V) p) {q : nerve Cᵒᵖ ⟶ B}
    (b : IsLocalization (Nerves.mark V.op) q) :
    ∃ s : B ⟶ A.op, SimplicialHo.Categorical s ∧ Related (q ≫ s) (oppositeUnit p) := by
  let _ := (nerve_localizes a).target
  obtain ⟨s,h⟩ := b.factor (nerve_localizes a).arrows
  exact ⟨s,(b.triangle h).mpr (nerve_localizes a),h⟩

end
end WeakUnits.Geometry.Joyal.Reversal
