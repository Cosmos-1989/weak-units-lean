module
public import WeakUnits.BlockRestriction

@[expose] public section

/-! # Unitalization by cartesian descent over repeated vertices -/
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

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Bar.Diagram.Deform (CartesianAlong)

structure LiftedBlocks (A : Marks (disk C) P) : Prop where
  kan : ∀ x, KanObject (P.obj x)
  unique : endpoints A
  anchor : Nonempty (Blocks.Anchored (repeats A) (P.obj (pt C)))
  lift : ∀ S j, KanFibration ((projection A S).val j)
  previous : ∀ S, CartesianAlong (projection A S) (Blocks.includeAll _)
  first : ∀ S, CartesianAlong (projection A S) (Blocks.tip _)

variable {A}
theorem recovered (h : LiftedBlocks A) : Recovered A := by
  obtain ⟨r⟩ := h.anchor
  intro S
  have v := Blocks.recover_family (diagram A S) (E := fun _ => repeats A)
    (Z := fun _ => P.obj (pt C)) (fun _ => r) (projection A S) (h.lift S)
    (h.previous S) (h.first S)
  exact ((HEquiv.of_iso (cones A S)).comp v).comp (HEquiv.of_iso (unmarked A S))

variable {P : Space (outer (theta n))} {A : Marks (disk (theta n)) P}

/-- The right extension carries a marking-preserving map which is an equivalence
at every shape, with the expected universal property against complete targets. -/
theorem unitalize (k : Fibrant P) (h : LiftedBlocks A) :
    ∃ p : Mor P (source A), p.Weak ∧
      ∃ c : Marking.Matches (marking A) (marks (outer (theta n)) (disk (theta n)) (model A)) p,
        ∀ T : Pre (theta (n+1)), Outer.CompleteSegal T → HEquiv (test c T) := by
  obtain ⟨p,w,c⟩ := comparison A k h.kan (recovered h) h.unique
  exact ⟨p,w,c,universal c w⟩

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
