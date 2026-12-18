module
public import WeakUnits.MarkedHomotopy
public import WeakUnits.LambdaZigzag

@[expose] public section

/-! # Marked realization of a span with a covering left leg -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

variable (a : Marking.Hom A B) (p : Mor Q (restrict (site n) X))
    (h : (B.valid X).has p.plain)

theorem sends_cover (c : a.Covers) (w : a.map.Weak) : Pointwise (send a) :=
  (detects _).mpr fun _ k =>
    a.equiv c w ((Forms.thetaForms n).restrict_fibrant k.fibrant.injective)

include h in
theorem marked_pre : (A.valid X).has (a.map.seq p).plain :=
  ((a.pre _).app ⟨_,h⟩).property

theorem cover_test (c : a.Covers) (w : a.map.Weak) :
    Presents A (a.map.seq p) (marked_pre a p h) ↔ Presents B p h := by
  apply forall_congr'
  intro T
  apply forall_congr'
  intro k
  have z := a.equiv c w ((Forms.thetaForms n).restrict_fibrant k.fibrant.injective)
  change HEquiv ((test _ p h T).thenMap (a.pre T)) ↔ _
  exact ⟨HEquiv.cancel_right z,fun b => b.comp z⟩

variable (q : Mor P (restrict (site n) X))
    (e : (P.maps _).cls q.plain = (P.maps _).cls (a.map.seq p).plain)

include e h in
theorem marked_span : (A.valid X).has q.plain := by
  refine A.components ?_ (marked_pre a p h)
  rw [Simp.quotient_zero,Simp.quotient_zero]
  exact e.symm

theorem span_test (c : a.Covers) (w : a.map.Weak) (k : CompleteSegal X) :
    Pointwise (Lambda.link A k q (marked_span a p h q e)) ↔ Presents B p h :=
  (Lambda.push_test _ _ _ _).trans
    ((presents_path e).trans (cover_test a p h c w))
end
end Realization
end Positive
end WeakUnits.Theta
