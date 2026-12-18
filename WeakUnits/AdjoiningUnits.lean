module
public import WeakUnits.PositiveDK

@[expose] public section

/-! # Completion of an outer positive Segal diagram with weak units -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Repetition (disk)
namespace Extension
namespace Pin
open Pasting (PartialMap Sub SimpIso)
open Boundary (Fills under Tests Good)
open Outer (Total CompleteSegal)
variable {P : Space (outer (theta n))} {A : Marks (disk (theta n)) P} {X : Pre (theta (n+1))}

variable (A) (f : Mor P (restrict (outer (theta n)) X))

/-- The map on simplicial mapping spaces, with its range restricted
to diagrams respecting the prescribed unit components. -/
def Presents : Prop :=
  ∀ T : Pre (theta (n+1)), CompleteSegal T →
    ∃ g : Map (X.maps T) ((marking A).valid T).toSimp,
      g.thenMap ((marking A).valid T).incl =
        (restriction (outer (theta n)) X T).thenMap (f.into _) ∧ HEquiv g

structure Realizes : Prop where
  complete : CompleteSegal X
  labels : ((marking A).valid X).has f.plain
  fixed : DK f
  universal : Presents A f

abbrev completed (A : Marks (disk (theta n)) P) := Realization.Completion.obj (n := n+1) (model A)
abbrev η (A : Marks (disk (theta n)) P) := Realization.Completion.unit (n := n+1) (model A)

variable {A}
theorem extend (fib : Fibrant P) (h : Quasi A) (g : Inner P) :
    ∃ v : Mor P (restrict (outer (theta n)) (completed A)), Realizes A v := by
  have l : InjectiveFibrant (model A) := injective A (Probes.object_kan fib)
  obtain ⟨p,w,c⟩ := comparison A fib (Probes.object_kan fib) (restoration fib h) h.unique
  have s := segal_fibrant fib p w l h.spinal g
  have t := inner_complete fib p w l h.spinal g
  let v := p.seq (arrow (outer (theta n)) (η A))
  refine ⟨v,Realization.Completion.complete _,
    ((test c (completed A)).app (η A).plain).property,?_,?_⟩
  · exact (DK.of_weak fib ((forms (theta n)).restrict_fibrant l) w).comp
      (.of_full (Mosaic.Flow.Travel.unit_essential s t) (Mosaic.Flow.Travel.fixed_unit s t))
  intro T r
  exact ⟨((η A).into T).thenMap (test c T),rfl,
    (Realization.Completion.equivalence _ T r).comp (universal c w T r)⟩

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
