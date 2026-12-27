module
public import Geometry.RealizedDiagrams

@[expose] public section

/-! # Maps from a shape presheaf to arbitrary Mathlib simplicial diagrams -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

abbrev Full (C : Theta.Cat) := (Shape C)ᵒᵖ ⥤ SSet.{0}

def opHom {x y : C.Obj} (f : C.hom x y) :
    (op (show Shape C from y)) ⟶ (op (show Shape C from x)) := Quiver.Hom.op f

def read (F : Full C) : Pre C where
  obj x := fromSet (F.obj (op x))
  act f := extract (F.map (opHom f))
  ident := by
    intro x n s
    exact congrArg (fun u => (extract u).app (m := n) s) (F.map_id (op x))
  comp := by
    intro x y z n f g s
    exact congrArg (fun u => (extract u).app (m := n) s)
      (F.map_comp (opHom g) (opHom f)).symm

theorem extract_comp {K L M : SSet.{0}} (f : K ⟶ L) (g : L ⟶ M) :
    extract (f ≫ g) = (extract f).thenMap (extract g) := rfl

def readMap {F G : Full C} (u : F ⟶ G) : Transform (read F) (read G) where
  val x := extract (u.app (op x))
  natural := by
    intro x y n f s
    exact congrArg (fun a => (extract a).app (m := n) s) (u.naturality (opHom f))

def target (X : Pre C) (F : Full C) : Transform X (read F) ≃ (simplicial X ⟶ F) where
  toFun a := {
    app := fun i => targetEquiv _ _ (a.val i.unop)
    naturality := by
      intro i j f
      apply SSet.hom_ext
      intro n
      exact ConcreteCategory.hom_ext _ _ fun s => a.natural f.unop s
  }
  invFun u := {
    val := fun x => extract (u.app (op x))
    natural := by
      intro x y n f s
      exact congrArg (fun a : diagram (X.obj y) ⟶ F.obj (op x) =>
        (extract a).app (m := n) s) (u.naturality (opHom f))
  }
  left_inv _ := Transform.ext fun _ _ _ => rfl
  right_inv _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def recover (F : Full C) : simplicial (read F) ≅ F :=
  NatIso.ofComponents (fun i => counit (F.obj i)) (by
    intro i j f
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end Sites

end
end WeakUnits.Geometry
