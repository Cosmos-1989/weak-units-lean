module
public import WeakUnits.DiagonalFaces

@[expose] public section

/-! # From diagonal boundary data to a horn of full columns -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

open Horn
variable {S : Pasting.Sub (simplex n)} {u : Arrow k n} {v : Arrow m n}
noncomputable section

def cross (S : Pasting.Sub (simplex n)) : Variable (asSet S.toSimp) (simplex n) where
  space u := joint S u.val
  grow r _ := fun _ k => pair_mono r k

def columns (S : Pasting.Sub (simplex n)) : Variable (asSet S.toSimp) (simplex n) where
  space _ := Pasting.full _
  grow _ _ := fun _ _ => trivial

theorem enlarge (S : Pasting.Sub (simplex n)) : (cross S).Le (columns S) :=
  fun _ => fun _ _ => trivial

theorem vertical_test (S : Pasting.Sub (simplex n)) (x) :
    VerticalTest ((Variable.inc (enlarge S)).val x) :=
  Variable.tested (enlarge S) (fun u => vertical u.property) x

variable (p : PartialMap S (diag X))

def crossFamily : Variable.Family (cross S) X where
  atSec u := {
    val := fun v h => pairLabel p u.val v h
    natural := by
      intro i m r v h
      obtain ⟨a,s,t⟩ := h.choose_spec
      exact (pairLabel_eq p _ a s (congrArg (Arrow.comp r) t)).trans
        ((X.obj _).comp r v ((X.act u.val).app (p.val _ a))).symm }
  natural := by
    intro i k m r u v h
    obtain ⟨a,s,t⟩ := h.choose_spec
    refine (pairLabel_eq p _ a (congrArg (Arrow.comp r) s) t).trans ?_
    exact (congrArg ((X.obj i).act v) (X.comp r u.val (p.val _ a)).symm).trans
      ((X.act r).natural v ((X.act u.val).app (p.val _ a))).symm

def fullFamily (S : Pasting.Sub (simplex n)) (t : (X.obj n).obj n) :
    Variable.Family (columns S) X where
  atSec u := ⟨fun v _ => read X u.val v t,fun r v _ => ((X.obj _).comp r v _).symm⟩
  natural r u v _ := (congrArg ((X.obj _).act v) (X.comp r u.val t).symm).trans
    ((X.act r).natural v _).symm

def top (z : Transform (columns S).total X) : PartialMap S (row X n) where
  val u h := (z.val _).app ⟨⟨u,h⟩,Arrow.ident _,trivial⟩
  natural r u h := z.natural r ⟨⟨u,h⟩,Arrow.ident _,trivial⟩

end

end Bisimplex
end WeakUnits.Theta
