module
public import Geometry.YonedaFaceColimit
public import WeakUnits.FreeCollapseTest
public import WeakUnits.StrictRepresentable
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

/-! # Strict Segal presheaves as the full subcategory orthogonal to the core inclusions -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Dimension Theta.Dimension.Quotients
namespace CollapseQuotient
variable {C : Theta.Cat} {n : ℕ} {x y z : (theta n).Obj}

abbrev Presheaves (C : Theta.Cat) := (Shape C)ᵒᵖ ⥤ Type

def data (F : Presheaves C) : SetPre C where
  obj x := F.obj (op (show Shape C from x))
  res f := F.map (Quiver.Hom.op (show (show Shape C from _) ⟶ (show Shape C from _) from f))
  ident x := ConcreteCategory.congr_hom (F.map_id _) x
  comp f g a := ConcreteCategory.congr_hom
    (F.map_comp (Quiver.Hom.op (show (show Shape C from _) ⟶ (show Shape C from _) from g))
      (Quiver.Hom.op (show (show Shape C from _) ⟶ (show Shape C from _) from f))).symm a

variable (S : Support C) (F : Presheaves C)

def strict (S : Support C) : ObjectProperty (Presheaves C) :=
  fun F => ∀ z : Shape C, Function.Bijective (fun a : CategoryTheory.yoneda.obj z ⟶ F =>
    (ProperFaces.Sc S z).ι ≫ a)

def restriction {z : C.Obj} (A : Part (yo (C := C) z)) :
    ((ProperFaces.domain A).toFunctor ⟶ F) ≃ Label A (data F) where
  toFun a := {
    val := fun {_} f h => a.app _ ⟨f,h⟩
    natural := fun f t h => ConcreteCategory.congr_hom
      (a.naturality (Quiver.Hom.op (show (show Shape C from _) ⟶
        (show Shape C from _) from f))) ⟨t,h⟩ }
  invFun l := {
    app := fun _ => TypeCat.ofHom fun a => l.val a.val a.property
    naturality := fun _ _ f => by ext a; exact l.natural f.unop _ _ }
  left_inv _ := rfl
  right_inv _ := rfl

def entire (z : Shape C) :
    (CategoryTheory.yoneda.obj z ⟶ F) ≃ Label (full (yo (C := C) z)) (data F) where
  toFun a := {
    val := fun {_} f _ => a.app _ f
    natural := fun f t _ => ConcreteCategory.congr_hom
      (a.naturality (Quiver.Hom.op (show (show Shape C from _) ⟶
        (show Shape C from _) from f))) t }
  invFun l := {
    app := fun _ => TypeCat.ofHom fun a => l.val a trivial
    naturality := fun _ _ f => by ext a; exact l.natural f.unop _ _ }
  left_inv _ := rfl
  right_inv _ := rfl

theorem criterion : strict S F ↔ StrictSegal S (data F) := by
  constructor
  · intro h z
    refine ⟨top _,?_,?_⟩
    · intro l
      obtain ⟨a,e⟩ := (h z).surjective ((restriction F _).symm l)
      exact ⟨entire F z a, (restriction F _).eq_symm_apply.mp e⟩
    intro p q e
    apply (entire F z).symm.injective
    apply (h z).injective
    exact congrArg (restriction F _).symm e
  intro h z
  constructor
  · intro p q e
    apply (entire F z).injective
    apply (h z).one
    exact congrArg (restriction F _) e
  intro p
  obtain ⟨a,e⟩ := (h z).onto (restriction F _ p)
  exact ⟨(entire F z).symm a, (restriction F _).injective e⟩

abbrev Models (n : ℕ) := (strict (Support.thetaSystem n)).FullSubcategory

def embedding (n : ℕ) : Shape (theta n) ⥤ Models n :=
  (strict (Support.thetaSystem n)).lift CategoryTheory.yoneda
    (fun z => (criterion _ _).mpr (Strings.Representable.strict_yo z))

end CollapseQuotient
end
end WeakUnits.Geometry.Sites
