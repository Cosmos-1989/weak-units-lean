module
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction

@[expose] public section

/-! # Factorization through a comparison invertible on resolved objects -/
namespace WeakUnits.Geometry.KanDerivation
open CategoryTheory
noncomputable section
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {S : C ⥤ C} (η : 𝟭 C ⟶ S)
    {F A B : C ⥤ E}
/-- The action of a functor on the resolution maps. -/
def shift (A : C ⥤ E) : A ⟶ S ⋙ A where
  app X := A.map (η.app X)
  naturality X Y f := by
    rw [← A.map_comp,Functor.comp_map,← A.map_comp]
    exact congrArg A.map (η.naturality f)

theorem move (α : F ⟶ A) :
    α ≫ shift η A = shift η F ≫ Functor.whiskerLeft S α := by
  exact NatTrans.ext (funext fun X => (α.naturality (η.app X)).symm)

variable (α : F ⟶ A) (β : F ⟶ B)
    (k : ∀ X, IsIso (α.app (S.obj X))) (l : ∀ X, IsIso (B.map (η.app X)))

def across (α : F ⟶ A) (k : ∀ X, IsIso (α.app (S.obj X))) :
    S ⋙ F ≅ S ⋙ A :=
  NatIso.ofComponents (fun X => @asIso _ _ _ _ (α.app (S.obj X)) (k X))
    (fun f => α.naturality (S.map f))

def shifted (l : ∀ X, IsIso (B.map (η.app X))) : B ≅ S ⋙ B :=
  NatIso.ofComponents (fun X => @asIso _ _ _ _ (B.map (η.app X)) (l X))
    (fun f => (shift η B).naturality f)

def interpolate (k : ∀ X, IsIso (α.app (S.obj X))) (l : ∀ X, IsIso (B.map (η.app X))) :
    A ⟶ B :=
  shift η A ≫ (across α k).inv ≫ Functor.whiskerLeft S β ≫ (shifted η l).inv

include k l in
theorem factor : α ≫ interpolate η α β k l = β := by
  have e : (across α k).hom = Functor.whiskerLeft S α := rfl
  have d : (shifted η l).hom = shift η B := rfl
  unfold interpolate
  rw [← Category.assoc,move,← e,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc,← move,← d,Category.assoc,Iso.hom_inv_id,Category.comp_id]

end
end WeakUnits.Geometry.KanDerivation
