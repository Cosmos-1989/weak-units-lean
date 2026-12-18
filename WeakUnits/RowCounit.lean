module
public import WeakUnits.LimitReading
public import WeakUnits.PositiveSpineFibration

@[expose] public section

/-! # The strict extension recovers all rectangular values of a fibrant Segal diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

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

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

open Pasting.Over.Fields (Record)
open Boundary

variable (S : Shape C)

include O in
theorem pointwise_spine (k : Fibrant R) (h : Segal R) :
    HEquiv ((boundary R).spine S).map :=
  spine_equiv O S k h (endpoint_fibration (fibrant R k))

include O in
theorem recovered (k : Fibrant R) (h : Segal R) : Mor.Weak (ε R) := by
  rintro ⟨a,t⟩
  apply HEquiv.cancel_right (h a t)
  rw [← spine_square O a t]
  exact (pointwise_spine O _ k h).comp (.of_iso (frame O a t))

include O in
theorem spinal (k : Fibrant R) (h : Segal R) : ∀ B, (boundary R).Spinal B := by
  intro B X U V i
  exact Probes.Spine.trivial (fibrant R k) B (pointwise_spine O B k h) i

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
