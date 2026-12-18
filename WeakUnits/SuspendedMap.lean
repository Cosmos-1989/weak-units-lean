module
public import WeakUnits.SuspensionTests

@[expose] public section

/-! # Suspending a transformation with its two prescribed endpoints -/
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

open Boundary (under)
open Outer (ob)
variable {X : Pre (wreath C)}

def Fixed (b : Fin 2 → (ob X).obj 0) (v : Transform P (under X)) :=
  ∀ {x n} (t : (P.obj x).obj n) i, (X.act (side x i)).app ((v.val x).app t) =
    (ob X).constant (b i) n

variable {b : Fin 2 → (ob X).obj 0} {v : Transform P (under X)}

def eval (b : Fin 2 → (ob X).obj 0) (v : Transform P (under X)) :
    Cell P R n → (X.obj R).obj n
  | .point i => (X.act ((wreath C).last R)).app ((ob X).constant (b i) n)
  | .slot j t => (X.act (gate R j)).app ((v.val _).app t)

theorem eval_read (h : Fixed b v) (f : Hom R (susp x)) (t : (P.obj x).obj n) :
    eval b v (read P f t) = (X.act f).app ((v.val x).app t) := by
  rcases either f with ⟨i,rfl⟩|⟨j,a,rfl⟩
  · rw [stop_read]
    exact (congrArg (X.act _).app (h t i).symm).trans (X.comp _ _ _)
  rw [gate_read]
  exact (congrArg (X.act _).app (v.natural a t)).trans (X.comp _ _ _)

def push (h : Fixed b v) : Transform (extend P) X where
  val R :=
    { app := eval b v
      natural := by
        rintro m n w (i|⟨j,t⟩)
        · exact (congrArg (X.act _).app ((ob X).constant_natural (b i) w).symm).trans
            ((X.act _).natural w _)
        exact (congrArg (X.act _).app ((v.val _).natural w _)).trans ((X.act _).natural w _) }
  natural := by
    rintro R T n f (i|⟨j,t⟩)
    · exact (congrArg (fun g => (X.act g).app ((ob X).constant (b i) n))
        ((wreath C).unique ((wreath C).mul f ((wreath C).last T))).symm).trans (X.comp _ _ _).symm
    exact (eval_read h _ t).trans (X.comp _ _ _).symm

def elem (P : Pre C) : Transform P (under (extend P)) where
  val x := ⟨read P (Theta.unit (susp x)),fun u t => (op_read u _ t).symm⟩
  natural := by
    intro x y n f t
    refine (up_read _ f t).symm.trans (Eq.trans ?_ (read_res (up f) _ t).symm)
    exact congrArg (fun g => read P g t) ((Theta.left _).trans (Theta.right _).symm)

theorem elem_side (t : (P.obj x).obj n) (i : Fin 2) :
    ((extend P).act (side x i)).app (((elem P).val _).app t) = Cell.point i := by
  refine (read_res (side x i) _ t).trans (Eq.trans ?_ (stop_read i t))
  exact congrArg (fun g => read P g t) (point_one rfl)
end
end TwoPoints
end Positive
end WeakUnits.Theta
