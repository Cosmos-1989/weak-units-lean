module
public import WeakUnits.EnrichedSiteCriterion

@[expose] public section

/-! # All diagonal steps of the comparison with complete iterated Segal diagrams -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}
open Theory (Pointwise Local)
variable {I : Index V W} {M : Pre C → Prop} {N : Pre D → Prop}
  {X Y : Pre C} {U Z : Pre D}

open Row (fibrantModel replace replace_fibrant replace_equiv)
open WeakUnits.Theta.Positive.Rect.Mixed.Presentation (theory)

variable {A B : Pre (shape (n+1) r)} {T : Pre (shape n (r+1))}

theorem represent (h : CSS (n+1) r A) :
    ∃ U, CSS n (r+1) U ∧ ∃ f : Transform A (extend U), Pointwise f := by
  let U := fibrantModel (restrict A)
  have k : CSS n (r+1) U := forward h (replace_fibrant (X := restrict A)
    (fun t => object_kan h.fibrant ((diagonal n r).obj t))) (replace _) (replace_equiv _)
  let b := Index.fullLift (F := diagonal n r) (X := A) (replace (restrict A))
  refine ⟨U,k,b,detect_map h (right k) b ?_⟩
  intro t
  apply HEquiv.cancel_right (evaluate k.prepared t)
  exact (congrArg (fun q => HEquiv (Transform.val q t)) (Index.full_lift
    (F := diagonal n r) (X := A) (replace (restrict A)))).mpr (replace_equiv _ _)

theorem comparison (n r : Nat) :
    Comparison (diagonal n r) (CSS (n+1) r) (CSS n (r+1)) where
  right := right
  evaluate h := evaluate h.prepared
  represent := represent

theorem detects (p : Transform A B) :
    Local (CSS (n+1) r) p ↔ Local (CSS n (r+1)) (p.pull (diagonal n r).toFun) :=
  (comparison _ _).local_iff (theory _ _) p

theorem adjoint (k : CSS n (r+1) T) (p : Transform (restrict A) T) :
    Local (CSS n (r+1)) p ↔ Local (CSS (n+1) r)
      (Index.fullLift (F := diagonal n r) (X := A) p) := by
  have t := (comparison n r).transpose (theory _ _) (theory _ _) k
    (Index.fullLift (F := diagonal n r) (X := A) p)
  exact (iff_of_eq (congrArg (Local (CSS n (r+1)))
    (Index.full_lift (F := diagonal n r) (X := A) p))).symm.trans t.symm

theorem rectangular (L : Multi.Class n) :
    Comparison (rho n) L.contains L.member where
  right h := h.2
  evaluate h := h.1.counit
  represent h := ⟨_,L.send h,_,Multi.unit_equiv (L.complete h)⟩

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
