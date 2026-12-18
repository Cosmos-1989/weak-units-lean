module
public import WeakUnits.RowAgreement
public import WeakUnits.RectangularUnitalization

@[expose] public section

/-! # Density after inner realization and extension along the positive wreath site -/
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

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice (theta n))} {I : Type} (B : Objects R (discrete I))

namespace Rows
open Pasting (Sub)
open Pasting.ComponentsOf (Closed cut)
open Unital.Extension (node)
open Unital.Extension.Pin
variable {u v w : I}

open Unital.Extension
open Row (boxes)
variable {P : Space (site n).step}
variable (rows : KanRows R) (g : Segal R) (e : Candidate B) (h : UnitLaws B e)
  (innerGood : CompleteSegal (rowAt R 1))

theorem density_at {X : Space (Unital.outer (theta n))}
    {A : Unital.Extension.Marks (Unital.Repetition.disk (theta n)) X}
    (k : Fibrant X) (h : Quasi A) (l : Inner X) :
    Mor.Weak (Ran.unit (next (rho n)) (X.pull (narrow (site n)))) := by
  have t := Probes.object_kan k
  have j : InjectiveFibrant (Unital.Extension.model A) := injective A t
  obtain ⟨p,w,_⟩ := comparison A k t (restoration k h) h.unique
  have s := segal_fibrant k p w j h.spinal l
  exact Ran.unit_weak (p.pull (narrow (site n))) t (object_kan j) w (Ran.density _ s)

include rows g h innerGood in
theorem smaller_dense : Mor.Weak (Ran.unit (next (rho n)) (smaller (site n) R)) :=
  density_at (fibrant _ (Ran.replaced rows)) (quasi B rows g e h)
    (inner_replacement B rows innerGood)

include B rows g in
theorem counit_weak : (counitRows (site n) R).Weak :=
  recovered (replacedObjects B) (Ran.replaced rows) (replace_segal B rows g)

variable (a : ArrowData P R) (o : Map (P.obj (pt (theta n))) (discrete I))
  (l : Aligned B a o)

include rows g h innerGood in
theorem extend_labels {T : Pre (theta (n+1))} (k : InjectiveFibrant T)
    (v : Mor (rectified R) (restrict (Unital.outer (theta n)) T)) :
    ∃ q : Mor P (restrict (site (n+1)) T),
      Short.Exact (pair B a o l) (v.pull (narrow (site n))) q := by
  have m := Probes.object_kan (fibrant _ (Ran.replaced rows))
  have j := Probes.object_kan (Ran.replaced rows)
  exact Short.adjust _ _ _ (agreement B a o l (rho n))
    (fun t => counit_weak B rows g ((withOrdinal (rho n)).obj t))
    (smaller_dense B rows g e h innerGood) m
    (fun t => j ((withOrdinal (rho n)).obj t)) ((Forms.thetaForms _).restrict_fibrant k) _

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
