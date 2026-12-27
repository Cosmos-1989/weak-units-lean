module
public import WeakUnits.HomologyAddition

@[expose] public section

/-! # A primitive period exhibits a direct summand isomorphic to the integers -/

namespace WeakUnits.Pasting.Integral
open Theta.Strings (endpoints triangle arrow_ext)
open Cylinder (const)
variable {X Y Z : Simp} {A B : Type}

open Integral.Sum

def many (s : Sum A) : Nat → Sum A
  | 0 => .zero
  | n+1 => .add (many s n) s

theorem repeated (s : Sum A) (f : A → Int) (n : Nat) :
    eval f (many s n) = (n : Int) * eval f s := by
  induction n with
  | zero => simp [many,eval]
  | succ n h =>
    rw [many,eval,h,Int.natCast_succ,Int.add_mul,Int.one_mul]

def multiple (s : Sum A) : Int → Sum A
  | .ofNat n => many s n
  | .negSucc n => .neg (many s (n+1))

theorem scaled (s : Sum A) (f : A → Int) (n : Int) :
    eval f (multiple s n) = n * eval f s := by
  cases n with
  | ofNat n => exact repeated _ _ _
  | negSucc n =>
    rw [multiple,eval,repeated,← Int.neg_mul]
    rfl

def Cycle.times (a : Cycle X) (n : Int) : Cycle X :=
  ⟨multiple a.chain n,fun g => by rw [scaled,a.closed,Int.mul_zero]⟩

namespace Primitive

def copies (a : Primitive X) (n : Int) := cls (a.cycle.times n)

theorem additive (a : Primitive X) (m n : Int) :
    a.copies (m+n) = a.copies m + a.copies n := by
  apply equal_eval
  intro f
  simp only [Cycle.plus,Cycle.times,eval,scaled,Int.add_mul]

theorem retract (a : Primitive X) (n : Int) :
    a.cocycle.pair (a.copies n) = n :=
  (scaled a.cycle.chain a.cocycle.value n).trans
    ((congrArg (n * ·) a.period).trans (Int.mul_one n))

theorem injective (a : Primitive X) : Function.Injective a.copies :=
  fun m n e => (a.retract m).symm.trans ((congrArg a.cocycle.pair e).trans (a.retract n))

end Primitive

end WeakUnits.Pasting.Integral
