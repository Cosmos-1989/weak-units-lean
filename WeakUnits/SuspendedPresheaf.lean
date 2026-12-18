module
public import WeakUnits.SuspendedRestriction

@[expose] public section

/-! # Suspension as a functor on simplicial presheaves -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace TwoPoints
noncomputable section
variable {P Q : Pre C} {R T U : Shape C} {i : Fin 2} {j : Fin R.len}

def op (w : Arrow m n) : Cell P R n → Cell P R m
  | .point i => .point i
  | .slot j t => .slot j ((P.obj _).act w t)

def space (P : Pre C) (R : Shape C) : Simp where
  obj := Cell P R
  act := op
  ident := by
    rintro _ (i|⟨j,t⟩)
    · rfl
    exact congrArg (Cell.slot j) ((P.obj _).ident t)
  comp := by
    rintro _ _ _ u v (i|⟨j,t⟩)
    · rfl
    exact congrArg (Cell.slot j) ((P.obj _).comp u v t)

theorem op_read (w : Arrow m n) (f : Hom R (susp x)) (t : (P.obj x).obj n) :
    op w (read P f t) = read P f ((P.obj _).act w t) := by
  rcases either f with ⟨i,rfl⟩|⟨j,a,rfl⟩
  · rw [stop_read,stop_read]; rfl
  rw [gate_read,gate_read]
  exact congrArg (Cell.slot j) ((P.act a).natural w t).symm

def extend (P : Pre C) : Pre (wreath C) where
  obj := space P
  act f :=
    { app := res P f
      natural := by
        rintro _ _ u (i|⟨j,t⟩)
        · rfl
        exact (op_read u _ t).symm }
  ident := by
    rintro R n (i|⟨j,t⟩)
    · rfl
    change read P (mul (Theta.unit R) (gate R j)) t = _
    erw [Theta.left,strict_gate]
  comp := by
    rintro R T U n f g (i|⟨j,t⟩)
    · rfl
    exact (read_res f (mul g (gate U j)) t).trans
      (congrArg (fun a => read P a t) (assoc f g _).symm)

def send (f : Transform P Q) : Cell P R n → Cell Q R n
  | .point i => .point i
  | .slot j t => .slot j ((f.val _).app t)

theorem send_read (f : Transform P Q) (g : Hom R (susp x)) (t : (P.obj x).obj n) :
    send f (read P g t) = read Q g ((f.val x).app t) := by
  rcases either g with ⟨i,rfl⟩|⟨j,a,rfl⟩
  · rw [stop_read,stop_read]; rfl
  rw [gate_read,gate_read]
  exact congrArg (Cell.slot j) (f.natural a t)

def map (f : Transform P Q) : Transform (extend P) (extend Q) where
  val _ :=
    { app := send f
      natural := by
        rintro _ _ u (i|⟨j,t⟩)
        · rfl
        exact congrArg (Cell.slot j) ((f.val _).natural u t) }
  natural := by
    rintro _ _ _ g (i|⟨j,t⟩)
    · rfl
    exact send_read f _ t
end
end TwoPoints
end Positive
end WeakUnits.Theta
