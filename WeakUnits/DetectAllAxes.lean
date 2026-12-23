module
public import WeakUnits.DetectConstant

@[expose] public section

/-! # Rectangular detection for arbitrary relative Segal families -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)
variable {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) K}
    {B : Boundary (restrict (site n) Y) L}

def Pointing.constant (X : Pre C) : Pointing (X.obj C.pt) X where
  val x := X.act (C.last x)
  natural := by
    intro x y n f t
    exact (X.comp f (C.last y) t).trans
      (congrArg (fun a => (X.act (x := x) (y := C.pt) a).app t) (C.unique _))

theorem detect_constant (k : CompleteSegal X)
    (w : ∀ t, HEquiv (X.act ((theta n).last ((rho n).obj t)))) :
    ∀ t, HEquiv (X.act ((theta n).last t)) :=
  (Pointing.constant X).detect (Boundary.good k.fibrant _) (object_kan k.fibrant.injective _)
    (Pasting.discrete_kan _) w

theorem detect_relative (p : Transform X Y)
    (g : Good A (Support.thetaSystem n)) (d : Good B (Support.thetaSystem n))
    (k : KanObject K) (l : KanObject L)
    (w : ∀ t, HEquiv (p.val ((rho n).obj t))) : ∀ t, HEquiv (p.val t) := by
  induction n generalizing K L with
  | zero =>
    rintro ⟨⟩
    exact w ()
  | succ n ih =>
    have v := ih (X := under (C := theta n) X) (Y := under (C := theta n) Y)
      (A := suspended (W := site n) A) (B := suspended (W := site n) B)
      (p.pull (suspension (theta n))) g.next d.next (g.tests.ends_kan k) (d.tests.ends_kan l)
      (fun t => w (1,t))
    intro R
    have w₀ := w (product (n+1)).pt
    rw [rho_terminal] at w₀
    have u := (Boundary.graphMap (C := theta n) p R).equiv
      (Pasting.KanFibration.domain (g.kan _) k) (Pasting.KanFibration.domain (d.kan _) l)
      (fun _ => g.tests.source _) (fun _ => d.tests.source _) w₀ (fun _ => v _)
    have h := ((HEquiv.of_trivial (g.spinal R)).comp (.of_iso (A.strings R))).comp u
    have e := Boundary.square (C := theta n) p A B R
    exact HEquiv.cancel_right (HEquiv.of_trivial (d.spinal R))
      (HEquiv.cancel_right (.of_iso (B.strings R)) ((congrArg HEquiv e).mp h))

abbrev multi (X : Pre (theta n)) := X.pull (rho n).toFun

theorem detect (g : SegalFibrant (Support.thetaSystem n) X)
    (d : SegalFibrant (Support.thetaSystem n) Y) (p : Transform X Y) :
    (∀ t, HEquiv ((p.pull (rho n).toFun).val t)) ↔ ∀ t, HEquiv (p.val t) :=
  ⟨detect_relative p (Boundary.good g _) (Boundary.good d _)
    (Pasting.discrete_kan _) (Pasting.discrete_kan _),fun w _ => w _⟩

end
end Rect

end Positive
end WeakUnits.Theta
