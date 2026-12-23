module
public import WeakUnits.SegalTransfer

@[expose] public section

/-! # Reflecting relative core conditions along pointwise equivalences -/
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

open Pasting (StringDiagram SimpIso KanFibration KanObject TrivialFibration HEquiv Sub)
open Pasting.Over.Fields (Record)
variable {X Y : Pre (wreath C)} {R : Shape C} {U V₁ : Sub K} {i : Pasting.Below U V₁}
    {A : Boundary (restrict W.step X) Z} {S : Support C} {J : Columns R}

variable {c : Prop} {L : Simp} {B : Boundary (restrict W.step Y) L}
variable (f : Transform X Y)

theorem spinal_reflection (g : Tests A S.wreathSystem c) (d : Good B S.wreathSystem)
    (a : KanObject Z) (b : KanObject L) (w : ∀ x, HEquiv (f.val x)) (R : Shape C) :
    A.Spinal R := by
  have h := ((w R).comp (HEquiv.of_trivial (d.spinal R))).comp (.of_iso (B.strings R))
  rw [← square f A B R] at h
  have e := (graphMap f R).equiv (KanFibration.domain (g.kan (pt C)) a)
    (KanFibration.domain (d.kan (pt C)) b)
    (fun _ => g.source _) (fun _ => d.tests.source _) (w _) (fun _ => w _)
  intro K U V i
  exact (KanFibration.trivial_iff (g.spine_fibration R)).mpr
    (HEquiv.cancel_right (.of_iso (A.strings R)) (HEquiv.cancel_right e h)) i

namespace Core
variable {L : Simp} {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) Z}
    {B : Boundary (restrict (site n) Y) L}

theorem reflect (g : Tests A (Support.thetaSystem n) False) (a : KanObject Z)
    (d : Good B (Support.thetaSystem n)) (b : KanObject L)
    (f : Transform X Y) (w : ∀ x, HEquiv (f.val x)) (x : (theta n).Obj) :
    Fills A ((Support.thetaSystem n).core x) i := by
  induction n generalizing Z L with
  | zero =>
    have e : (Support.thetaSystem 0).core x = full _ := Part.ext fun _ => iff_of_true trivial trivial
    rw [e]
    exact full_lift _
  | succ n ih =>
    change Fills A ((Support.thetaSystem n).wreathSystem.core x) i
    erw [← cover_core (Support.thetaSystem n) x]
    exact covered (spinal_reflection (S := Support.thetaSystem n) (W := site n) f g d a b w x)
      (fun j => ih (X := under X) (Y := under Y) (A := suspended A) (B := suspended B)
        g.next (g.ends_kan a) d.next (d.tests.ends_kan b) (f.pull (suspension (theta n)))
        (fun _ => w _) (Shape.slot x j))

end Core
end
end Boundary
end Positive
end WeakUnits.Theta
