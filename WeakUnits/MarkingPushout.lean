module
public import WeakUnits.MarkingData

@[expose] public section

/-! # The parametric pushout property of simultaneous cylinder attachments -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting.Cylinder (const)
namespace Marks
variable {B : Collapses C} (A : Marks B X)

variable {A}

def read (p : Transform (A.attach.tensor K) T) : A.Data K T where
  old := (A.inclusion.tensor K).thenMap p
  endMap a :=
    { app := fun s => (p.val _).app (A.bottom a (C.unit _) _,s)
      natural := fun u s => (p.val _).natural u (A.bottom a (C.unit _) _,s) }
  path a :=
    { app := fun t => (p.val _).app (A.tube a (C.unit _) t.2,t.1)
      natural := fun u t => (p.val _).natural u (A.tube a (C.unit _) t.2,t.1) }
  start := by
    intro a n s
    have e : A.tube a (C.unit _) (const 0 n) = A.base (A.cell a n) :=
      (A.start _ _ _).trans (congrArg A.base (X.ident _))
    exact congrArg (fun v => (p.val (B.upper a.1)).app (m := n) (v,s)) e
  finish := by
    intro a n s
    have e : A.tube a (C.unit _) (const 1 n) =
        A.bottom a (C.mul (B.arrow a.1) (C.unit _)) n :=
      (A.finish _ _ _).trans (congrArg (fun f => A.bottom a f n)
        ((C.left _).trans (C.right _).symm))
    exact (congrArg (fun v => (p.val (B.upper a.1)).app (m := n) (v,s)) e).trans
      (p.natural (B.arrow a.1) (n := n) (A.bottom a (C.unit _) n,s))

theorem recover (p : Transform (A.attach.tensor K) T) : (read p).assemble = p := by
  apply Transform.ext
  rintro x n ⟨v,s⟩
  refine Quot.inductionOn v ?_
  intro t
  cases t with
  | base => rfl
  | bottom a f =>
    exact (p.natural f (n := n) (A.bottom a (C.unit _) n,s)).symm.trans
      (congrArg (fun g => (p.val x).app (m := n) (A.bottom a g n,s)) (C.right f))
  | tube a f u =>
    exact (p.natural f (n := n) (A.tube a (C.unit _) u,s)).symm.trans
      (congrArg (fun g => (p.val x).app (m := n) (A.tube a g u,s)) (C.right f))

theorem Data.ext {D E : A.Data K T} (h : D.old = E.old)
    (b : ∀ a, D.endMap a = E.endMap a) (p : ∀ a, D.path a = E.path a) : D = E := by
  cases D
  cases E
  cases h
  cases funext b
  cases funext p
  rfl

theorem read_assemble (D : A.Data K T) : read D.assemble = D :=
  Data.ext rfl (fun a => Pasting.Map.ext fun s => T.ident ((D.endMap a).app s))
    (fun a => Pasting.Map.ext fun s => T.ident ((D.path a).app s))

theorem pushout (D : A.Data K T) :
    ∃ p, read p = D ∧ ∀ q : Transform (A.attach.tensor K) T, read q = D → q = p :=
  ⟨D.assemble,read_assemble D,fun q e => (recover q).symm.trans (congrArg Data.assemble e)⟩

end Marks
end WeakUnits.Theta
