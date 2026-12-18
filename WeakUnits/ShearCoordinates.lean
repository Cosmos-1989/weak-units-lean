module
public import WeakUnits.FanTriangles

@[expose] public section

/-! # Two triangular shear maps control all the rays of a marked string -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

namespace Shear
open Pasting.Coordinates (Gives joint)
open Pasting.Arc (fibre)
variable (E : Diagram ord)

structure Pairwise (E : Diagram ord) : Prop where
  head : ∀ n, Gives (forgetFirst E n) (E.res (first n))
  tail : ∀ n, Gives (E.res (initial (n+1))) (E.res (last (n+1)))
  left : Gives (E.res (first 1)) (E.res (long 1))
  right : Gives (forgetFirst E 1) (E.res (long 1))

variable {E}

theorem trace {a b d : Nat} {p : ord.Hom a b} {q : ord.Hom b d} {r : ord.Hom a d}
    (E : Diagram ord) (w : ord.mul p q = r) : (E.res q).thenMap (E.res p) = E.res r :=
  Pasting.Map.ext fun t => (E.comp p q t).trans (congrArg (fun u => (E.res u).app t) w)

theorem extend_last (u : Pairwise E) (n : Nat) :
    Gives (E.res (initial (n+1))) (E.res (long (n+1))) := by
  have a : Gives (E.res (initial (n+1)))
      ((E.res (add.map (last n))).thenMap (E.res (up.val (1 : Nat)))) :=
    (trace E (final_last n)).symm ▸ u.tail n
  have w := u.tail 0
  erw [show initial 1 = first 1 from double rfl rfl,
    show last 1 = up.val (1 : Nat) from double rfl rfl] at w
  have b := Pasting.Coordinates.change (square E (final_first n)) w u.left a
  exact (trace E (final_long n)) ▸ b

theorem project_ray (u : Pairwise E) (v : Vtx n) :
    Gives (forgetFirst E n) (E.res (ray v)) := by
  cases n with
  | zero =>
    have h : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.isLt))
    subst v
    exact u.head 0
  | succ n =>
    refine Fin.cases (u.head _) (fun w => ?_) v
    have a : Gives (forgetFirst E (n+1))
        ((E.res (add.map (ray w))).thenMap (E.res (first 1))) :=
      (trace E (initial_first w)).symm ▸ u.head (n+1)
    have b := Pasting.Coordinates.change (square E (initial_last w)) (u.head 1) u.right a
    exact (trace E (initial_long w)) ▸ b

theorem forget_cartesian (u : Pairwise E) (f : ord.Hom m n) :
    Pasting.Over.Cartesian (forgetFirst E n) (forgetFirst E m) (forget_square E f) := by
  apply Pasting.Coordinates.cartesian (forget_square E f) (u.head m)
  change Gives _ ((E.res (add.map f)).thenMap (E.res (ray (0 : Vtx m))))
  erw [trace E (ray_natural f 0)]
  exact project_ray u _

end Shear
end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
