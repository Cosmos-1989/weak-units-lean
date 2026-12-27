module
public import Geometry.ConstantNerves
public import WeakUnits.FixedNatural

@[expose] public section

/-! # Simplicial and topological presheaves on the category of shapes -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

/-- Index the presheaf by the actual objects, arrows and composition law
of the specified site. -/
def Shape (C : Theta.Cat) := C.Obj

instance (C : Theta.Cat) : SmallCategory (Shape C) where
  Hom := C.hom
  id := C.unit
  comp := C.mul
  id_comp := C.left
  comp_id := C.right
  assoc := C.assoc

def simplicial (X : Pre C) : (Shape C)ᵒᵖ ⥤ SSet.{0} where
  obj i := diagram (X.obj i.unop)
  map f := arrow (X.act f.unop)
  map_id i := by
    rw [← arrow_id]
    exact congrArg arrow (Pasting.Map.ext fun t => X.ident t)
  map_comp f g := by
    rw [← arrow_comp]
    exact congrArg arrow (Pasting.Map.ext fun t => (X.comp g.unop f.unop t).symm)

def transform (a : Transform X Y) : simplicial X ⟶ simplicial Y where
  app i := arrow (a.val i.unop)
  naturality i j f := by
    change arrow (X.act f.unop) ≫ arrow (a.val j.unop) =
      arrow (a.val i.unop) ≫ arrow (Y.act f.unop)
    rw [← arrow_comp,← arrow_comp]
    exact congrArg arrow (Pasting.Map.ext fun t => a.natural f.unop t)

def transformations (X Y : Pre C) : Transform X Y ≃ (simplicial X ⟶ simplicial Y) where
  toFun := transform
  invFun u := {
    val := fun x => extract (u.app (op x))
    natural := by
      intro x y n f s
      let g : (show Shape C from x) ⟶ (show Shape C from y) := f
      have h := u.naturality g.op
      exact congrArg (fun p : diagram (X.obj y) ⟶ diagram (Y.obj x) =>
        p.app (op ⦋n⦌) s) h
  }
  left_inv _ := Transform.ext fun _ _ _ => rfl
  right_inv _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def topological (X : Pre C) : (Shape C)ᵒᵖ ⥤ TopCat.{0} := simplicial X ⋙ SSet.toTop

def map (a : Transform X Y) : topological X ⟶ topological Y :=
  Functor.whiskerRight (transform a) SSet.toTop

theorem map_value (a : Transform X Y) (x : Shape C) :
    (map a).app (op x) = realize (a.val x) := rfl

theorem identity (X : Pre C) : map (Transform.id X) = 𝟙 (topological X) := by
  ext i : 2
  exact realize_id (X.obj i.unop)

theorem comp (a : Transform X Y) (b : Transform Y Z) :
    map (a.thenMap b) = map a ≫ map b := by
  ext i : 2
  exact realize_comp (a.val i.unop) (b.val i.unop)

theorem square {W : Pre C} (a : Transform X Y) (b : Transform Y W)
    (c : Transform X Z) (d : Transform Z W) (e : a.thenMap b = c.thenMap d) :
    map a ≫ map b = map c ≫ map d := by rw [← comp,e,comp]

end Sites

end
end WeakUnits.Geometry
