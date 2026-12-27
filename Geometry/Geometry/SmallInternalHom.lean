module
public import Geometry.SmallFamilies
public import Geometry.SmallKanComplex

@[expose] public section

/-! # The function complex is Mathlib’s internal hom, naturally in both inputs -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Small
open SSet MonoidalCategory
variable {K L M : SSet.{0}} {X Y Z : Pasting.Simp}

open Pasting (functions Arrow)
open Theta (times)
variable {P Q : SSet.{0}}

open MonoidalClosed

def post (K : SSet.{0}) (f : L ⟶ M) : Mapping K L ⟶ Mapping K M :=
  arrow (Pasting.Functions.post (fromSet K) (extract f))

theorem postcompose (f : P ⟶ Mapping K L) (a : L ⟶ M) :
    represent K M P (f ≫ post K a) = represent K L P f ≫ a := rfl

def compare (K L : SSet.{0}) : Mapping K L ⟶ (ihom K).obj L :=
  curry (represent K L _ (𝟙 _))

theorem compare_eq (f : P ⟶ Mapping K L) :
    f ≫ compare K L = curry (represent K L P f) := by
  rw [compare,← curry_natural_left,← parameter,Category.comp_id]

def internal (K L : SSet.{0}) : Mapping K L ≅ (ihom K).obj L where
  hom := compare K L
  inv := (represent K L _).symm (uncurry (𝟙 _))
  hom_inv_id := by
    apply (represent K L _).injective
    rw [parameter,Equiv.apply_symm_apply,← uncurry_natural_left,Category.comp_id,
      compare,uncurry_curry]
  inv_hom_id := by rw [compare_eq,Equiv.apply_symm_apply,curry_uncurry]

theorem internal_pre (f : K ⟶ L) (M : SSet.{0}) :
    restrict f M ≫ (internal K M).hom = (internal L M).hom ≫ (MonoidalClosed.pre f).app M := by
  change _ ≫ compare K M = compare L M ≫ _
  rw [compare_eq,compare,curry_pre_app,← precompose,Category.id_comp]

theorem internal_post (K : SSet.{0}) (f : L ⟶ M) :
    post K f ≫ (internal K M).hom = (internal K L).hom ≫ (ihom K).map f := by
  change _ ≫ compare K M = compare K L ≫ _
  rw [compare_eq,compare,← curry_natural_right,← postcompose,Category.id_comp]

theorem iso (e : K ≅ L) : Large.IsHomotopyEquivalence e.hom :=
  ⟨e.inv,by rw [e.hom_inv_id]; exact .refl _,by rw [e.inv_hom_id]; exact .refl _⟩

theorem square {f : K ⟶ L} {g : P ⟶ Q} (a : K ≅ P) (b : L ≅ Q)
    (e : f ≫ b.hom = a.hom ≫ g) :
    Large.IsHomotopyEquivalence f ↔ Large.IsHomotopyEquivalence g := by
  have h := congrArg extract e
  rw [Sites.extract_comp,Sites.extract_comp] at h
  rw [equivalence,equivalence]
  have l := equivalence.mp (iso a)
  have r := equivalence.mp (iso b)
  exact ⟨fun v => Pasting.HEquiv.cancel_left l (h ▸ v.comp r),
    fun v => Pasting.HEquiv.cancel_right r (h.symm ▸ l.comp v)⟩

end Small
end
end WeakUnits.Geometry
