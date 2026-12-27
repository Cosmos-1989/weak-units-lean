module
public import WeakUnits.SelectedTowerCoverage
public import WeakUnits.SpanRecognition

@[expose] public section

/-! # The actual rectangular span presents the labelling tested on the native tower -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)
open Theta.Positive
noncomputable section
open Native Native.FourNerve
open Family.Mark (fibres)
open Native.Recognition (Covers)

open Native.Recognition.Rectangular (Span Covered restrictLabel)
open Rect (rho)

def nativeLabel : Recognition.Family (FourNerve.tower U.model) (fun _ => X) :=
  fun _ => U.forward.seq U.labelling

theorem weak_inverse {n} {P Q : Theta.Positive.Space (site n)}
    {p : Mor P Q} {q : Mor Q P} (a : p.seq q = P.id) (b : q.seq p = Q.id) : p.Weak :=
  fun x => Pasting.HEquiv.of_iso ⟨p.val x,q.val x,
    fun t => congrArg (fun g => (Mor.val g x).app t) a,
    fun t => congrArg (fun g => (Mor.val g x).app t) b⟩

def nativeSpan : Span (FourNerve.tower U.model) (fun _ => X) where
  apex _ := U.joint
  left _ := (U.left.seq U.backward).pull (rho 4)
  right _ := U.r
  weak _ x := (Pasting.HEquiv.of_trivial (U.compared.left x)).comp
    (weak_inverse U.backward_forward U.forward_backward ((rho 4).obj x))

theorem pulled_square {n} {P Q : Theta.Positive.Space (site n)} {T : Pre (theta n)}
    (f : Mor P Q) (q : Mor Q (restrict (site n) T)) (p : Mor P (restrict (site n) T))
    (h : (P.maps _).cls (f.seq q).plain = (P.maps _).cls p.plain) :
    let R := restrict (site n) T
    (Ran.derived (P.pull (rho n)) (R.pull (rho n))).cls
      ((Ran.contramap (f.pull (rho n)) (R.pull (rho n))).induce.app
        ((Ran.coherent (rho n) Q R).app q.plain)) =
    (Ran.derived (P.pull (rho n)) (R.pull (rho n))).cls
      ((Ran.asDerived _ _).app (p.pull (rho n)).plain) := by
  refine (congrArg (Ran.coherent (rho n) P (restrict (site n) T)).components h).trans ?_
  rw [Ran.factors]
  rfl

theorem presents_label : U.nativeSpan.Represents (restrictLabel U.nativeLabel) := by
  intro a
  apply pulled_square (U.left.seq U.backward) (U.forward.seq U.labelling) U.right
  have e : (U.left.seq U.backward).seq (U.forward.seq U.labelling) =
      U.left.seq U.labelling :=
    congrArg (fun g => U.left.seq (Mor.seq g U.labelling)) U.backward_forward
  rw [e]
  exact U.along_left.symm

end
end Representative
end WeakUnits.Rewriting.Construction
