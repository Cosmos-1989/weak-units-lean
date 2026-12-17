module
public import WeakUnits.MarkingActions

@[expose] public section

/-! # Mapping out of the attached cylinders with an arbitrary simplicial parameter -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting.Cylinder (const)
namespace Marks
variable {B : Collapses C} (A : Marks B X)

def marked (p : Transform (X.tensor K) T) (a : A.Idx) : Map K (T.obj (B.upper a.1)) where
  app t := (p.val _).app (A.cell a _,t)
  natural := by
    intro m n u t
    have e : (A.cell a m,K.act u t) = ((X.tensor K).obj (B.upper a.1)).act u (A.cell a n,t) :=
      Prod.ext ((X.obj _).constant_natural _ u).symm rfl
    exact (congrArg (p.val _).app e).trans ((p.val _).natural u _)

structure Data (K : Simp) (T : Pre C) where
  old : Transform (X.tensor K) T
  endMap : ∀ a : A.Idx, Map K (T.obj (B.lower a.1))
  path : ∀ a : A.Idx, Map (times K (simplex 1)) (T.obj (B.upper a.1))
  start : ∀ a {n} (s : K.obj n), (path a).app (s,const 0 n) = (A.marked old a).app s
  finish : ∀ a {n} (s : K.obj n), (path a).app (s,const 1 n) =
    (T.act (B.arrow a.1)).app ((endMap a).app s)

namespace Data
variable {A} (D : A.Data K T)

def value (s : K.obj n) : A.PartAt x n → (T.obj x).obj n :=
  Quot.lift (fun t => match t with
    | .base w => (D.old.val _).app (w,s)
    | .bottom a f => (T.act f).app ((D.endMap a).app s)
    | .tube a f u => (T.act f).app ((D.path a).app (s,u))) (by
      intro p q h
      cases h with
      | start a f =>
        exact (congrArg (T.act f).app (D.start a s)).trans
          (D.old.natural f (n := n) (A.cell a n,s)).symm
      | finish a f =>
        exact (congrArg (T.act f).app (D.finish a s)).trans (T.comp f _ _))

def assemble : Transform (A.attach.tensor K) T where
  val x := ⟨fun t => D.value t.2 t.1,by
    intro m n u t
    obtain ⟨v,s⟩ := t
    refine Quot.inductionOn v ?_
    intro z
    cases z with
    | base w => exact (D.old.val x).natural u (w,s)
    | bottom a f =>
      exact (congrArg (T.act f).app ((D.endMap a).natural u s)).trans ((T.act f).natural u _)
    | tube a f t =>
      exact (congrArg (T.act f).app ((D.path a).natural u (s,t))).trans ((T.act f).natural u _)⟩
  natural := by
    intro x y n f t
    obtain ⟨v,s⟩ := t
    refine Quot.inductionOn v ?_
    intro z
    cases z with
    | base w => exact D.old.natural f (w,s)
    | bottom a g => exact (T.comp f g ((D.endMap a).app s)).symm
    | tube a g u => exact (T.comp f g ((D.path a).app (s,u))).symm

theorem restrict : (A.inclusion.tensor K).thenMap D.assemble = D.old := rfl

end Data
end Marks
end WeakUnits.Theta
