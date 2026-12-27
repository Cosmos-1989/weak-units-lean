module
public import Geometry.SiteTargets
public import WeakUnits.PositiveDerived

@[expose] public section

/-! # The positive subcategory and its simplicial presheaves in Mathlib -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
namespace Sites
variable {C : Theta.Cat} {W : Wide C} {P Q : Positive.Space W}

def Pos (_W : Wide C) := C.Obj

instance (W : Wide C) : SmallCategory (Pos W) where
  Hom x y := {f : C.hom x y // W.has f}
  id x := ⟨C.unit x,W.unit x⟩
  comp f g := ⟨C.mul f.val g.val,W.comp f.property g.property⟩
  id_comp f := Subtype.ext (C.left f.val)
  comp_id f := Subtype.ext (C.right f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

def inclusion (W : Wide C) : Pos W ⥤ Shape C where
  obj x := x
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev PositiveDiagram (W : Wide C) := (Pos W)ᵒᵖ ⥤ SSet.{0}

def positive (P : Positive.Space W) : PositiveDiagram W where
  obj x := Geometry.diagram (P.obj x.unop)
  map f := Geometry.arrow (P.act f.unop.val f.unop.property)
  map_id i := by
    rw [← arrow_id]
    exact congrArg Geometry.arrow (Pasting.Map.ext fun t => P.ident t)
  map_comp f g := by
    rw [← arrow_comp]
    exact congrArg Geometry.arrow (Pasting.Map.ext fun t =>
      (P.comp g.unop.val f.unop.val g.unop.property f.unop.property t).symm)

def posOp {x y : C.Obj} (f : C.hom x y) (h : W.has f) :
    (op (show Pos W from y)) ⟶ (op (show Pos W from x)) :=
  Quiver.Hom.op (show (show Pos W from x) ⟶ (show Pos W from y) from ⟨f,h⟩)

def readPositive (F : PositiveDiagram W) : Positive.Space W where
  obj x := fromSet (F.obj (op x))
  act f h := extract (F.map (posOp f h))
  ident := by
    intro x n s
    exact congrArg (fun u => (extract u).app (m := n) s) (F.map_id (op x))
  comp := by
    intro x y z n f g h k s
    exact congrArg (fun u => (extract u).app (m := n) s)
      (F.map_comp (posOp g k) (posOp f h)).symm

def readPositiveMap {F G : PositiveDiagram W} (a : F ⟶ G) :
    Mor (readPositive F) (readPositive G) where
  val x := extract (a.app (op x))
  natural := by
    intro x y n f h s
    exact congrArg (fun u => (extract u).app (m := n) s) (a.naturality (posOp f h))

def recoverPositive (F : PositiveDiagram W) : positive (readPositive F) ≅ F :=
  NatIso.ofComponents (fun i => counit (F.obj i)) (by
    intro i j f
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def positiveHom (F G : PositiveDiagram W) :
    Mor (readPositive F) (readPositive G) ≃ (F ⟶ G) where
  toFun a := {
    app := fun i => (counit _).inv ≫ Geometry.arrow (a.val i.unop) ≫ (counit _).hom
    naturality := by
      intro i j f
      apply SSet.hom_ext
      intro n
      exact ConcreteCategory.hom_ext _ _ fun s => a.natural f.unop.val f.unop.property s
  }
  invFun := readPositiveMap
  left_inv _ := Mor.ext fun _ _ _ => rfl
  right_inv _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end Sites

end
end WeakUnits.Geometry
