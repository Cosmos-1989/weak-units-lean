module
public import Geometry.PositiveDiagrams
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic

@[expose] public section

/-! # A left Kan extension of arbitrary simplicial diagrams in Mathlib -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
namespace Sites
variable {C : Theta.Cat} {W : Wide C} {P Q : Positive.Space W}

namespace Extension
variable (R : Forms W) (F : PositiveDiagram W)

/-- The coproduct formula using reduced arrows. -/
def extend : Full C := simplicial (R.lan (readPositive F))

def unit : F ⟶ (inclusion W).op ⋙ extend R F :=
  positiveHom _ _ (R.eta (readPositive F))

def localEquiv (G : Full C) : Transform (R.lan (readPositive F)) (read G) ≃
    Mor (readPositive F) (readPositive ((inclusion W).op ⋙ G)) where
  toFun := R.back (P := readPositive F) (T := read G)
  invFun := R.extend (P := readPositive F) (T := read G)
  left_inv := R.extend_back (P := readPositive F) (T := read G)
  right_inv := R.back_extend (P := readPositive F) (T := read G)

def adjunction (G : Full C) :
    (extend R F ⟶ G) ≃ (F ⟶ (inclusion W).op ⋙ G) :=
  (target _ G).symm.trans ((localEquiv R F G).trans (positiveHom _ _))

theorem formula {G : Full C} (v : extend R F ⟶ G) :
    adjunction R F G v = unit R F ≫ Functor.whiskerLeft (inclusion W).op v :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

def desc (A : (inclusion W).op.LeftExtension F) :
    Functor.LeftExtension.mk (extend R F) (unit R F) ⟶ A :=
  StructuredArrow.homMk ((adjunction R F A.right).symm A.hom)
    ((formula R F _).symm.trans ((adjunction R F A.right).apply_symm_apply A.hom))

theorem unique (A : (inclusion W).op.LeftExtension F)
    (f : Functor.LeftExtension.mk (extend R F) (unit R F) ⟶ A) :
    f = desc R F A := by
  apply StructuredArrow.hom_ext
  apply (adjunction R F A.right).injective
  rw [formula,formula]
  exact (StructuredArrow.w f).trans (StructuredArrow.w (desc R F A)).symm

theorem isLeftKanExtension : (extend R F).IsLeftKanExtension (unit R F) :=
  ⟨⟨Limits.IsInitial.ofUniqueHom (desc R F) (unique R F)⟩⟩

end Extension

end Sites

end
end WeakUnits.Geometry
