module
public import WeakUnits.RepeatExtension
public import WeakUnits.DerivedStrictification

@[expose] public section

/-! # The counit at a coherent system of marked repetitions -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

variable (A : Marks B P)

abbrev apex (W : Wide C) (x : C.Obj) : Entry W x := ⟨x,C.unit x,trivial⟩

def value (x : C.Obj) : Map ((model A).obj x) (P.obj x) :=
  (((system A).incl.val x).thenMap ((full P x).eval (apex W x)))

abbrev source := restrict W (model A)

def counit : (Ran.derived (source A) P).obj 0 :=
  Ran.family (F := embed W) (P := right A) (T := P) (system A).incl.plain

theorem at_apex (x : C.Obj) : Ran.localMap (counit A) x = value A x := by
  apply Pasting.Map.ext
  intro m t
  have h := congrArg (fun s => ((full P x).eval (apex W x)).app
      ((Mor.val s x).app (m := m) (t,Arrow.drop m)))
    (Ran.write_read (F := embed W) (P := right A) (T := P) (system A).incl.plain)
  have e : ((right A).act (C.unit x) trivial).app (((right A).obj x).act (Arrow.ident m) t) = t :=
    ((right A).ident _).trans (((right A).obj x).ident t)
  exact (congrArg (Ran.localMap (counit A) x).app e.symm).trans h

def Recovered := ∀ x, HEquiv (value A x)

theorem counit_weak (k : Fibrant P) (h : ∀ x, KanObject (P.obj x)) (r : Recovered A) :
    ∃ f : Mor (source A) P, f.Weak ∧ ∀ x, Homotopic (f.val x) (value A x) := by
  obtain ⟨f,e⟩ := Ran.strictify k h (counit A)
  have t (x) := (e x).trans (.of_eq (at_apex A x))
  exact ⟨f,fun x => HEquiv.transport (t x).symm (r x),t⟩

theorem marked (i : B.kind) (v : ((model A).obj (B.lower i)).obj n) :
    (A.sub i).has ((value A _).app (((model A).act (B.arrow i)).app v)) := by
  let a := apex W (B.upper i)
  let g : (cell W B i (C.unit _)).To (a.push (B.arrow i) trivial) :=
    ⟨_,W.unit _,(C.left _).trans ((C.left _).trans (C.right _).symm)⟩
  have h := v.property _ i _ g
  exact (congrArg (A.sub i).has ((P.ident _).trans (eval_res a (B.arrow i) v.val).symm)).mp h

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
