module
public import Geometry.ProperFaceElements
public import Geometry.UniversalDeformation
public import Geometry.SmallWeakMaps

@[expose] public section

/-! # Naturality of the category-of-elements formula for the homotopy colimit -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Support Theta.Support.Boundary
namespace ProperFaces
variable {C : Theta.Cat} {S : Support C} {z : C.Obj}

variable (D : Cover S z) {x y : (Shape C)ᵒᵖ}

def reindex (f : x ⟶ y) : values D x ⟶ values D y where
  app p := ((pieces D).obj p).map f
  naturality _ _ g := (((pieces D).map g).naturality f).symm

def bar : (Shape C)ᵒᵖ ⥤ SSet.{0} where
  obj x := CategoryTheory.nerve (values D x).Elements
  map f := CategoryTheory.nerveMap (reindex D f).mapElements
  map_id x := by
    have h : reindex D (𝟙 x) = 𝟙 (values D x) := by
      apply NatTrans.ext
      funext p
      exact ((pieces D).obj p).map_id x
    rw [h]
    rfl
  map_comp {x y t} f g := by
    have h : reindex D (f ≫ g) = reindex D f ≫ reindex D g := by
      apply NatTrans.ext
      funext p
      exact ((pieces D).obj p).map_comp f g
    rw [h]
    rfl

def barIso : simplicial (hocolim D) ≅ bar D :=
  NatIso.ofComponents (chains D) (by
    intro x y f
    apply SSet.hom_ext
    intro u
    apply ConcreteCategory.hom_ext
    intro a
    exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))

abbrev projection := transform (augmentation D)

theorem weak : ∀ x, Small.weak ((projection D).app x) :=
  fun x => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv
    (Pasting.HEquiv.of_contract (contract D x.unop)))

theorem universal (x : (Shape C)ᵒᵖ) :
    Fibrewise.Universal (SSet.toTop.map ((projection D).app x)).hom :=
  let s := Fibrewise.realize_split (contract D x.unop)
  ⟨⟨s⟩,s.contractible,fun b => s.lifts_contractible b,fun b => ⟨s.reindex b⟩⟩

end ProperFaces
end
end WeakUnits.Geometry.Sites
