module
public import WeakUnits.CompleteProducts

@[expose] public section

/-! # Detecting every globe marking on the projections of a family -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (KanFibration KanObject TrivialFibration HEquiv Sub)
variable {I : Type} {R : I → Simp} {T : I → Pre C} {A : Boundary (restrict W X) Z}
    {B : ∀ i, Boundary (restrict W (T i)) (R i)} {S : Support C}

open Disks (globes)
open Outer (Total)
variable {X Y : Pre (theta n)} {T : I → Pre (theta n)}
    {A : Boundary (restrict (site n) X) Z}
    {B : ∀ i, Boundary (restrict (site n) (T i)) (R i)}

def Marked (X : Pre (theta n)) (j : Fin n) (t : (X.obj ((globes n).upper j)).obj m) :=
  (X.act ((globes n).arrow j)).saturation.has t

theorem Marked.post (f : Transform X Y) (j : Fin n)
    {t : (X.obj ((globes n).upper j)).obj m} (h : Marked X j t) :
    Marked Y j ((f.val _).app t) :=
  Pasting.ComponentsOf.move_image (f := X.act ((globes n).arrow j))
    (g := Y.act ((globes n).arrow j)) (i := f.val _) (j := f.val _) (f.natural _) h

theorem Pack.marked (p : Pack A B) (d : ∀ i, Good (B i) (Support.thetaSystem n))
    (c : ∀ i, Total n (T i) (B i)) (j : Fin n)
    (t : (X.obj ((globes n).upper j)).obj m)
    (h : ∀ i, Marked (T i) j (((p.proj i).val _).app t)) :
    Marked X j t := by
  induction n generalizing Z R with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    revert t
    refine Fin.cases ?_ (fun j => ?_) j
    · intro t g
      change (Outer.one (C := theta n) X).saturation.has t
      rw [← p.units d (fun i => (c i).first)]
      exact g
    intro t g
    exact ih (p.next d) (fun i => (d i).next) (fun i => (c i).next) j t g
end
end Boundary
end Positive
end WeakUnits.Theta
