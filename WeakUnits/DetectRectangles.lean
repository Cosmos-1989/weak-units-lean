module
public import WeakUnits.SampleSegal

@[expose] public section

/-! # Rectangular values detect pointwise equivalences between Segal diagrams -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Full

open Unital.Extension.Pin (unital_spine)
variable {Y Z : Pre (delta C)}

open Pasting (StringDiagram)
open Boundary (closed good tests)
open Unital.Extension.Pin (unitStep)
variable {X : Pre (wreath C)} {S : Support C}

variable {T : Pre (wreath C)} (f : Transform X T)

abbrev onSample : Transform (sample X) (sample T) := f.pull (index C).toFun

theorem detects (k : SegalFibrant S.wreathSystem X) (l : SegalFibrant S.wreathSystem T)
    (w : ∀ t, HEquiv ((onSample f).val t)) : ∀ t, HEquiv (f.val t) := by
  have g := good k (Wide.all C).step
  have d := good l (Wide.all C).step
  intro R
  have p := (Boundary.graphMap f R).equiv (object_kan k.injective _) (object_kan l.injective _)
    (fun _ => g.tests.source _) (fun _ => d.tests.source _) (w (0,C.pt))
    (fun i => w (1,Shape.slot R i))
  have h := ((HEquiv.of_trivial (g.spinal R)).comp
    (.of_iso ((closed (Wide.all C).step X).strings R))).comp p
  rw [Boundary.square f (closed (Wide.all C).step X) (closed (Wide.all C).step T) R] at h
  exact HEquiv.cancel_right (HEquiv.of_trivial (d.spinal R))
    (HEquiv.cancel_right (.of_iso ((closed (Wide.all C).step T).strings R)) h)

abbrev transpose (p : Transform (sample X) Y) : Transform X (recover Y) :=
  Index.fullLift (F := index C) p

theorem transpose_eval (p : Transform (sample X) Y) :
    (onSample (transpose p)).thenMap (εfull Y) = p :=
  Index.full_lift (F := index C) p

theorem transpose_equiv (p : Transform (sample X) Y) (k : SegalFibrant S.wreathSystem X)
    (l : SegalFibrant S.wreathSystem (recover Y)) (r : Regular Y)
    (w : ∀ t, HEquiv (p.val t)) : ∀ t, HEquiv ((transpose p).val t) := by
  apply detects _ k l
  intro t
  apply HEquiv.cancel_right (r.counit t)
  change HEquiv (((onSample (transpose p)).thenMap (εfull Y)).val t)
  rw [transpose_eval]
  exact w t


end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
