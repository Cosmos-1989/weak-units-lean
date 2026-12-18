module
public import WeakUnits.ArrowTriangles

@[expose] public section

/-! # Outer composition is a natural operation on the presheaf of witnesses -/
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

theorem first_of_output (t : Witness f g x n) :
    (srcMap X x).app ((X.act (leg x .out)).app t.shape) = (ob X).constant a n := by
  have h : (srcMap X x).app ((X.act (leg x .out)).app t.shape) =
      (srcMap X x).app ((X.act (leg x .fst)).app t.shape) :=
    by
      refine (X.comp _ _ _).trans (Eq.trans ?_ (X.comp _ _ _).symm)
      exact congrArg (fun e => (X.act e).app t.shape) (point_one rfl)
  exact h.trans ((congrArg (srcMap X x).app t.left).trans (src_input f t.entry))

theorem last_of_output (t : Witness f g x n) :
    (dstMap X x).app ((X.act (leg x .out)).app t.shape) = (ob X).constant c n := by
  have h : (dstMap X x).app ((X.act (leg x .out)).app t.shape) =
      (dstMap X x).app ((X.act (leg x .snd)).app t.shape) :=
    by
      refine (X.comp _ _ _).trans (Eq.trans ?_ (X.comp _ _ _).symm)
      exact congrArg (fun e => (X.act e).app t.shape) (point_one rfl)
  exact h.trans ((congrArg (dstMap X x).app t.right).trans (dst_input g t.entry))

def output : Transform (composites f g) (hom X a c) where
  val x :=
    { app := fun t => ⟨(X.act (leg x .out)).app t.shape, first_of_output f g t,last_of_output f g t⟩
      natural := fun w _ => Subtype.ext ((X.act (leg x .out)).natural w _) }
  natural w _ := Subtype.ext (Twin.out_act w _).symm

def precompose (k : Transform Q P) : Transform (composites (k.thenMap f) (k.thenMap g))
    (composites f g) where
  val x :=
    { app := fun t => ⟨(k.val x).app t.entry,t.shape,t.left,t.right⟩
      natural := fun w _ => Witness.ext ((k.val x).natural w _) rfl }
  natural w _ := Witness.ext (k.natural w _) rfl

theorem pre_base (k : Transform Q P) : (precompose f g k).thenMap (base f g) =
    (base (k.thenMap f) (k.thenMap g)).thenMap k := rfl

theorem pre_output (k : Transform Q P) : (precompose f g k).thenMap (output f g) =
    output (k.thenMap f) (k.thenMap g) := rfl
end Action
end
end Outer

end Positive
end WeakUnits.Theta
