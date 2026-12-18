module
public import WeakUnits.CoherentMarking
public import WeakUnits.YonedaLimit
public import WeakUnits.DiagramHomotopy

@[expose] public section

/-! # Strict representatives for coherent maps into an injectively fibrant diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

open Pasting (Homotopic KanObject)

def component (r : (derived P Q).obj n) (x : C.Obj) :
    Map (times (P.obj x) (simplex n)) (Q.obj x) where
  app t := eval r (Bar.String.const (J := Rect.params W) x _) t.2 t.1
  natural := by
    intro k m u t
    refine Eq.trans ?_ (eval_move r (Bar.String.const (J := Rect.params W) x m) t.2 u t.1).symm
    refine Eq.trans ?_ (Q.ident _).symm
    exact congrArg (eval r (Bar.String.const (J := Rect.params W) x k) (u.comp t.2))
      (P.ident _).symm

def localMap (r : (derived P Q).obj 0) (x : C.Obj) : Map (P.obj x) (Q.obj x) :=
  ⟨fun t => (component r x).app (t,Arrow.drop _),
    fun u t => (component r x).natural u (t,Arrow.drop _)⟩

theorem local_strict (f : Mor P Q) (x : C.Obj) :
    localMap ((asDerived P Q).app f.plain) x = f.val x :=
  Pasting.Map.ext fun t => (eval_strict (identical W) f.plain
    (Bar.String.const (J := Rect.params W) x _) (Arrow.drop _) t).trans (Q.ident _)

theorem local_path {r q : (derived P Q).obj 0}
    (e : (derived P Q).cls r = (derived P Q).cls q) (x : C.Obj) :
    Homotopic (localMap r x) (localMap q x) := by
  have p : Components.Path (derived P Q).edges r q := Quotient.exact e
  clear e
  induction p with
  | step a =>
    obtain ⟨u,rfl,rfl⟩ := a
    exact .step ⟨fun z t => (component u x).app (z,t),
      fun v z t => (component u x).natural v (z,t),fun _ => rfl,fun _ => rfl⟩
  | rev _ h => exact .symm h
  | concat _ _ h j => exact .trans h j

theorem strictify (k : Fibrant Q) (h : ∀ x, KanObject (Q.obj x)) (r : (derived P Q).obj 0) :
    ∃ f : Mor P Q, ∀ x, Homotopic (f.val x) (localMap r x) := by
  obtain ⟨t,e⟩ := (inclusion P k h).onto r
  rw [← Mor.plain_forget t] at e
  exact ⟨Mor.forget t,fun x => .trans (.of_eq (local_strict _ _).symm) (local_path e x)⟩

end Ran
end Positive
end WeakUnits.Theta
