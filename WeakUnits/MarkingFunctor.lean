module
public import WeakUnits.MarkingActions
public import WeakUnits.FixedNatural

@[expose] public section

/-! # Strict functoriality on maps preserving the marked vertices -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting.Cylinder (const)
namespace Marks
variable {B : Collapses C} (A : Marks B X)

variable {A} {D : Marks B Y} {E : Marks B Z}

structure Hom (A : Marks B X) (D : Marks B Y) where
  map : Transform X Y
  keep : ∀ i (v : (X.obj (B.upper i)).obj 0), A.has i v → D.has i ((map.val _).app v)

namespace Hom
variable (h : Hom A D)

def send (a : A.Idx) : D.Idx :=
  ⟨a.1,(h.map.val _).app a.2.val,h.keep _ _ a.2.property⟩

theorem marked_cell (a : A.Idx) (n) :
    D.cell (h.send a) n = (h.map.val (B.upper a.1)).app (A.cell a n) :=
  ((h.map.val _).natural (Arrow.drop n) _).symm

theorem marked_at (a : A.Idx) (f : C.hom x (B.upper a.1)) (n) :
    D.atCell (h.send a) f n = (h.map.val x).app (A.atCell a f n) :=
  (congrArg (Y.act f).app (h.marked_cell a n)).trans (h.map.natural f _).symm

def act : A.PartAt x n → D.PartAt x n :=
  Quot.lift (fun v => match v with
    | .base t => D.base ((h.map.val x).app t)
    | .bottom a f => D.bottom (h.send a) f n
    | .tube a f u => D.tube (h.send a) f u) (by
      intro p q e
      cases e with
      | start a f =>
        exact (D.start (h.send a) f _).trans (congrArg D.base (h.marked_at a f n))
      | finish a f => exact D.finish (h.send a) f _)

def push : Transform A.attach D.attach where
  val x := ⟨h.act,by
    intro m n u t
    refine Quot.inductionOn t ?_
    intro p
    cases p with
    | base s => exact congrArg D.base ((h.map.val x).natural u s)
    | _ => rfl⟩
  natural := by
    intro x y n f t
    refine Quot.inductionOn t ?_
    intro p
    cases p with
    | base s => exact congrArg D.base (h.map.natural f s)
    | _ => rfl

theorem natural : A.inclusion.thenMap h.push = h.map.thenMap D.inclusion := rfl

def identity (A : Marks B X) : Hom A A := ⟨Transform.id _,fun _ _ t => t⟩
def seq (g : Hom D E) : Hom A E :=
  ⟨h.map.thenMap g.map,fun i v t => g.keep i _ (h.keep i v t)⟩

theorem unit (A : Marks B X) : (identity A).push = Transform.id _ := by
  apply Transform.ext
  intro x n t
  refine Quot.inductionOn t ?_
  intro p
  cases p <;> rfl

theorem comp (g : Hom D E) : (h.seq g).push = h.push.thenMap g.push := by
  apply Transform.ext
  intro x n t
  refine Quot.inductionOn t ?_
  intro p
  cases p <;> rfl

end Hom
end Marks
end WeakUnits.Theta
