module
public import WeakUnits.MarkingCylinder

@[expose] public section

/-! # Functorial operators on the marked pushout and monicity of the original diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting.Cylinder (const)
namespace Marks
variable {B : Collapses C} (A : Marks B X)

def vmap (u : Arrow m n) : A.PartAt x n → A.PartAt x m :=
  Quot.lift (fun t => match t with
    | .base s => A.base ((X.obj x).act u s)
    | .bottom a f => A.bottom a f m
    | .tube a f v => A.tube a f (u.comp v)) (by
      intro t s e
      cases e with
      | start a f => exact (A.start a f _).trans (congrArg A.base (A.vertical a f u).symm)
      | finish a f => exact A.finish a f _)

def hmap (f : C.hom x y) : A.PartAt y n → A.PartAt x n :=
  Quot.lift (fun t => match t with
    | .base s => A.base ((X.act f).app s)
    | .bottom a g => A.bottom a (C.mul f g) n
    | .tube a g v => A.tube a (C.mul f g) v) (by
      intro t s e
      cases e with
      | start a g => exact (A.start a _ _).trans (congrArg A.base (A.horizontal a f g n).symm)
      | finish a g =>
        exact (A.finish a (C.mul f g) n).trans (congrArg (fun h => A.bottom a h n) (C.assoc f g _)))

def attach : Pre C where
  obj x :=
    { obj := A.PartAt x
      act := A.vmap
      ident := by
        intro n t
        refine Quot.inductionOn t ?_
        intro z
        cases z with
        | base s => exact congrArg A.base ((X.obj x).ident s)
        | _ => rfl
      comp := by
        intro m n k u v t
        refine Quot.inductionOn t ?_
        intro z
        cases z with
        | base s => exact congrArg A.base ((X.obj x).comp u v s)
        | _ => rfl }
  act f := ⟨A.hmap f,by
    intro m n u t
    refine Quot.inductionOn t ?_
    intro z
    cases z with
    | base s => exact congrArg A.base ((X.act f).natural u s)
    | _ => rfl⟩
  ident := by
    intro x n t
    refine Quot.inductionOn t ?_
    intro z
    cases z with
    | base s => exact congrArg A.base (X.ident s)
    | bottom a f => exact congrArg (fun h => A.bottom a h n) (C.left f)
    | tube a f u => exact congrArg (fun h => A.tube a h u) (C.left f)
  comp := by
    intro x y z n f g t
    refine Quot.inductionOn t ?_
    intro w
    cases w with
    | base s => exact congrArg A.base (X.comp f g s)
    | bottom a l => exact congrArg (fun h => A.bottom a h n) (C.assoc f g l).symm
    | tube a l u => exact congrArg (fun h => A.tube a h u) (C.assoc f g l).symm

def inclusion : Transform X A.attach :=
  ⟨fun _ => ⟨A.base,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def detect : A.PartAt x n → Option ((X.obj x).obj n) :=
  Quot.lift (fun t => match t with
    | .base s => some s
    | .bottom _ _ => none
    | .tube a f u => if u.last = 0 then some (A.atCell a f n) else none) (by
      intro t s e
      cases e <;> rfl)

theorem mono (x : C.Obj) (n) : Function.Injective (@(A.inclusion.val x).app n) :=
  fun _ _ h => Option.some.inj (congrArg (A.detect (x := x) (n := n)) h)

end Marks
end WeakUnits.Theta
