module
public import WeakUnits.TreeSquare

@[expose] public section

/-! # Evaluation on a well-formed family of subtrees gives a map over the base -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

open Raw
namespace Square
variable {p : Transform Y Z}

variable (s : Square J X p)
  {a : Input J X i}

def Solved (a : Input J X i) :=
  ∀ {x n} (u : ((J i).src.obj x).obj n), ∃ t, s.Ready (a u) t

variable {s} (q : s.Solved a)

def val (q : s.Solved a) (u : ((J i).src.obj x).obj n) : (Y.obj x).obj n :=
  Classical.choose (q u)

theorem ready (q : s.Solved a) (u : ((J i).src.obj x).obj n) : s.Ready (a u) (val q u) :=
  Classical.choose_spec (q u)

def assembled (q : s.Solved a) (h : Compatible a) : Transform (J i).src Y where
  val _ :=
    { app := val q
      natural := fun u t => Option.some.inj ((ready q _).1.symm.trans
        ((congrArg s.eval (h.v u t).symm).trans ((ready q t).2.2.1 u))) }
  natural f t := Option.some.inj ((ready q _).1.symm.trans
    ((congrArg s.eval (h.h f t).symm).trans ((ready q t).2.2.2 f)))

theorem filler (q : s.Solved a) (h : Admissible a) (l : Lifts (J i).inc p) :
    ∃ w, s.Fits a (s.results a) w := by
  have e : (assembled q h.toCompatible).thenMap p =
      (J i).inc.thenMap ((cell h).thenMap s.bottom) := by
    refine Eq.trans (b := (boundary h).thenMap s.bottom) ?_ ?_
    · exact Transform.ext fun _ _ u => (ready q u).2.1 (h.children u)
    exact congrArg (fun f => f.thenMap s.bottom) (restrict_cell h).symm
  obtain ⟨w,r,t⟩ := l _ _ e
  exact ⟨w,fun u => (ready q u).1.trans (congrArg some (apply_eq r u).symm),fun _ => t⟩

end Square
end
end SmallObject
end WeakUnits.Theta
