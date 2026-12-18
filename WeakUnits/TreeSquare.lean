module
public import WeakUnits.TreeFunctor

@[expose] public section

/-! # A consistent choice of fillers on a tree of lifting problems -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

structure Square (J : I → Test C) (X : Pre C) {Y Z : Pre C} (p : Transform Y Z) where
  top : Transform X Y
  bottom : Transform (free J X) Z
  comm : top.thenMap p = (unit J X).thenMap bottom

open Raw
namespace Square
variable {p : Transform Y Z}

variable (s : Square J X p)
  {a : Input J X i}

abbrev Answers (J : I → Test C) (Y : Pre C) (i : I) :=
  HomSet (J i).src (fun x n => Option ((Y.obj x).obj n))

def Fits (a : Input J X i) (v : Answers J Y i) (w : Transform (J i).dst Y) :=
  (∀ {x n} (t : ((J i).src.obj x).obj n), v t = some ((w.val x).app (((J i).inc.val x).app t))) ∧
  ∀ h : Admissible a, w.thenMap p = (cell h).thenMap s.bottom

def fill (a : Input J X i) (v : Answers J Y i) (t : ((J i).dst.obj x).obj n) :
    Option ((Y.obj x).obj n) :=
  if k : ∃ w, s.Fits a v w then some (((Classical.choose k).val _).app t) else none

def eval : ∀ {x n}, Raw J X x n → Option ((Y.obj x).obj n)
  | x, _, .old t => some ((s.top.val x).app t)
  | _, _, .add _ a t _ => s.fill a (fun u => eval (a u)) t

def results (a : Input J X i) : Answers J Y i := fun t => s.eval (a t)

theorem on_cell (q : ∃ w, s.Fits a (s.results a) w) (t : ((J i).dst.obj x).obj n) :
    s.eval (plug a t) = some (((Classical.choose q).val x).app t) := by
  by_cases h : (J i).Old t
  · obtain ⟨u,rfl⟩ := h
    rw [inside]
    exact (Classical.choose_spec q).1 u
  rw [outside a t h]
  exact dite_eq_left q

def Ready (v : Raw J X x n) (t : (Y.obj x).obj n) :=
  s.eval v = some t ∧
  (∀ g : Good v, (p.val x).app t = (s.bottom.val x).app (m := n) ⟨v,g⟩) ∧
  (∀ {m} (u : Arrow m n), s.eval (vert u v) = some ((Y.obj x).act u t)) ∧
    (∀ {y} (f : C.hom y x), s.eval (horiz f v) = some ((Y.act f).app t))

end Square
end
end SmallObject
end WeakUnits.Theta
