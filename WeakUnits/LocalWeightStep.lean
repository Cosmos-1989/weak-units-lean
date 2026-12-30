module
public import WeakUnits.WeightedLocalPair
public import WeakUnits.LocalizeAttachments

@[expose] public section

/-! # Simultaneous attachment of the ordinary pairs at a fixed weight -/
namespace WeakUnits.Theta.Weights
open Site Collapse Attachment
noncomputable section
variable {n : Nat} {N : SetPre (theta n)} {A : Part N}
  (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
  {x y : (theta n).Obj}

abbrev New (w : Weight) :=
  {v : {s // W.count s = w} // ¬ A.has v.val}

def attachments (w : Weight) :
    Site.Attachment (W.principal.grading.before w) (W.principal.grading.before w.succ)
      (fun i : W.New w => W.M i.val.val) (fun i => W.L i.val.val) :=
  ((W.principal.grading.cells w).keep (fun i => ¬ A.has i.val)
    (fun _ h => W.absent (Classical.byContradiction h))).localize

theorem comparison (w : Weight) (i : W.New w) :
    (W.attachments w).atCell i =
      (LocalPair.evaluate (W.earlier i.val.val)).seq (W.principal.grading.forget i.val.val) := rfl

theorem simultaneous (m : Erasure.Suitable A) (w : Weight) {T : Pre (theta n)}
    (k : SegalFibrant (Support.thetaSystem n) T) :
    Pasting.TrivialFibration (restrictMap T (W.attachments w).old) := by
  apply (exact_mapping _).mp
  apply (W.attachments w).exact
  intro i
  exact (exact_mapping _).mpr (W.local_trivial i.property m k)

include W in
theorem by_local_pairs (m : Erasure.Suitable A) {T : Pre (theta n)}
    (k : SegalFibrant (Support.thetaSystem n) T) :
    Pasting.TrivialFibration (restrictMap T (top A)) := by
  apply (exact_mapping _).mp
  apply W.principal.grading.exhaust
  exact fun w => (exact_mapping _).mpr (W.simultaneous m w k)

end
end WeakUnits.Theta.Weights
