module
public import WeakUnits.ArrowFamilies

@[expose] public section

/-! # The full presheaf of composites for two composable families of arrows -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

variable (f : Transform P (hom X a b)) (g : Transform P (hom X b c))

abbrev input (f : Transform P (hom X a b)) (x : C.Obj) := (f.thenMap (forget _ _)).val x

theorem src_input (t : (P.obj x).obj n) :
    (srcMap X x).app ((input f x).app t) = (ob X).constant a n :=
  ((f.val x).app t).property.1

theorem dst_input (t : (P.obj x).obj n) :
    (dstMap X x).app ((input f x).app t) = (ob X).constant b n :=
  ((f.val x).app t).property.2

structure Witness (x : C.Obj) (n : Nat) where
  entry : (P.obj x).obj n
  shape : (X.obj (panel x)).obj n
  left : (X.act (leg x .fst)).app shape = (input f x).app entry
  right : (X.act (leg x .snd)).app shape = (input g x).app entry

namespace Witness
variable {f g}

theorem ext {u v : Witness f g x n} (e : u.entry = v.entry) (h : u.shape = v.shape) : u = v := by
  cases u; cases v; cases e; cases h; rfl

def vertical (w : Arrow m n) (p : Witness f g x n) : Witness f g x m where
  entry := (P.obj x).act w p.entry
  shape := (X.obj (panel x)).act w p.shape
  left := ((X.act _).natural w _).trans ((congrArg ((X.obj _).act w) p.left).trans
    ((input f x).natural w _).symm)
  right := ((X.act _).natural w _).trans ((congrArg ((X.obj _).act w) p.right).trans
    ((input g x).natural w _).symm)

def horizontal (w : C.hom x y) (p : Witness f g y n) : Witness f g x n where
  entry := (P.act w).app p.entry
  shape := (X.act (bothCols w)).app p.shape
  left := (Twin.col_act w (0 : Fin 2) _).symm.trans ((congrArg (X.act _).app p.left).trans
    ((f.thenMap (forget _ _)).natural w _).symm)
  right := (Twin.col_act w (1 : Fin 2) _).symm.trans ((congrArg (X.act _).app p.right).trans
    ((g.thenMap (forget _ _)).natural w _).symm)

end Witness

def panels (C : Cat) : Fun C (wreath C) where
  obj := panel
  map := bothCols
  ident := Rect.block_unit 2
  comp _ _ := Rect.block_mul (Arrow.ident 2) (Arrow.ident 2) _ _

def composites : Pre C where
  obj x :=
    { obj := Witness f g x
      act := Witness.vertical
      ident := fun _ => Witness.ext ((P.obj x).ident _) ((X.obj (panel x)).ident _)
      comp := fun _ _ _ => Witness.ext ((P.obj x).comp _ _ _) ((X.obj (panel x)).comp _ _ _) }
  act v := ⟨Witness.horizontal v,fun w _ =>
    Witness.ext ((P.act v).natural w _) ((X.act (bothCols v)).natural w _)⟩
  ident _ := Witness.ext (P.ident _) ((X.pull (panels C)).ident _)
  comp v w _ := Witness.ext (P.comp v w _) ((X.pull (panels C)).comp v w _)

def base : Transform (composites f g) P := ⟨fun _ => ⟨Witness.entry,fun _ _ => rfl⟩,fun _ _ => rfl⟩
def data : Transform (composites f g) (X.pull (panels C)) :=
  ⟨fun _ => ⟨Witness.shape,fun _ _ => rfl⟩,fun _ _ => rfl⟩
end Action
end
end Outer

end Positive
end WeakUnits.Theta
