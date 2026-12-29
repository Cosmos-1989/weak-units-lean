module
public import WeakUnits.RawEquivalence
public import WeakUnits.RestrictRuns
public import WeakUnits.GeneratedPresheaves

@[expose] public section

/-! # Small expressions for the support of a square over a local equivalence -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded
open Pasting.Restriction
abbrev pairObj (U V : Pre C) : Bool → Pre C
  | false => U
  | true => V
variable {A B : Pre C} {b : Bool}
/-- The available operations are independent of both large corners of the
square. A branch records a simplex of the attaching domain. -/
inductive Expr (J : I → Test C) (A B : Pre C) : Bool → C.Obj → Nat → Type
  | seed {b : Bool} {x : C.Obj} {n : Nat} (t : ((pairObj A B b).obj x).obj n) : Expr J A B b x n
  | vertical {b : Bool} {x : C.Obj} {m n : Nat} (u : Arrow m n) : Expr J A B b x n → Expr J A B b x m
  | horizontal {b : Bool} {x y : C.Obj} {n : Nat} (f : C.hom x y) : Expr J A B b y n → Expr J A B b x n
  | forward {x : C.Obj} {n : Nat} : Expr J A B false x n → Expr J A B true x n
  | node {b : Bool} {x : C.Obj} {n : Nat} (i : I)
      (a : ∀ {y m}, ((J i).src.obj y).obj m → Expr J A B b y m)
      (t : ((J i).dst.obj x).obj n) (h : ¬ (J i).Old t) : Expr J A B b x n
  | branch {b : Bool} {x y : C.Obj} {n m : Nat} (i : I) (v : ((J i).src.obj y).obj m) :
      Expr J A B b x n → Expr J A B b y m
  | back {x : C.Obj} {n : Nat} : Expr J A B true x n → Expr J A B false x n
  | sweep {b : Bool} {x : C.Obj} {n : Nat} (s : List Bool) (u : Arrow n 1) : Expr J A B b x n → Expr J A B b x n

def child (i : I) (u : ((J i).src.obj y).obj m) : Raw J X x n → Option (Raw J X y m)
  | .old _ => none
  | .add j a _ _ => if e : j = i then some (a (e.symm ▸ u)) else none

theorem child_node (u : ((J i).src.obj y).obj m) {a : Raw.Input J X i}
    {t : ((J i).dst.obj x).obj n} {h : ¬ (J i).Old t} :
    child i u (.add i a t h) = some (a u) := by
  simp [child]

abbrev Branches (J : I → Test C) (X : Pre C) (i : I) :=
  ∀ {y m}, ((J i).src.obj y).obj m → Option (Raw J X y m)

def assemble (i : I) (a : Branches J X i)
    (t : ((J i).dst.obj x).obj n) (h : ¬ (J i).Old t) : Option (Raw J X x n) :=
  if d : ∀ {y m} (u : ((J i).src.obj y).obj m), ∃ r, a u = some r then
    some (.add i (fun u => (d u).choose) t h)
  else none

theorem assembled {a : Branches J X i} {v : Raw.Input J X i}
    (p : ∀ {y m} (u : ((J i).src.obj y).obj m), a u = some (v u))
    (t : ((J i).dst.obj x).obj n) (h : ¬ (J i).Old t) :
    assemble i a t h = some (.add i v t h) := by
  have d : ∀ {y m} (u : ((J i).src.obj y).obj m), ∃ r, a u = some r :=
    fun u => ⟨_,p u⟩
  rw [assemble,dite_eq_left (@d)]
  have e : (fun {y m} (u : ((J i).src.obj y).obj m) => (d u).choose) = @v :=
    funext fun _ => funext fun _ => funext fun u =>
      Option.some.inj ((d u).choose_spec.symm.trans (p u))
  exact congrArg (fun a : Raw.Input J X i => some (Raw.add i a t h)) e

end Bounded
end
end WeakUnits.Theta
