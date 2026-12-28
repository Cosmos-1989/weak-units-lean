module
public import WeakUnits.TruncatedUnion
public import WeakUnits.TopPairCoproduct

@[expose] public section

/-! # Zero truncation is detected on the summands indexed by all prescribed pairs -/

namespace WeakUnits.Theta.TopPair
open Site Collapse Pasting
noncomputable section
variable {n k m : Nat} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))

theorem discrete_fibre {L : Pasting.Simp} {D : Type}
    (q : Pasting.Map L (Pasting.discrete D)) (d : D) (t : Pasting.Truncated L) :
    Pasting.Truncated (q.fibre d) := by
  let R : Pasting.Sub L := ⟨fun x => q.app x = d,fun u x h => (q.natural u x).trans h⟩
  have c : Pasting.ComponentsOf.Closed R := by
    intro k m p r e h
    exact (q.descend_eq r).symm.trans ((congrArg q.descend e.symm).trans
      ((q.descend_eq p).trans h))
  change Pasting.Truncated R.toSimp
  exact Pasting.Fillers.union_zero c t

theorem stratum_zero (p : TopPair N) (t : Pasting.Truncated (total a)) :
    Pasting.Truncated (stratum a p) :=
  ((topRim n).atPair (K := N.pull (Reduction.top n).r) ((Reduction.top n).extend a)
    (raise p)).symm.truncated (discrete_fibre _ _ t)

theorem total_zero (h : ∀ p : TopPair N, Pasting.Truncated (stratum a p)) :
    Pasting.Truncated (total a) := by
  let d := height (n+1)
  let f : Transform (N.pull (Reduction.top n).r).const T := (Reduction.top n).extend a
  apply (d.base f (topGlobe (n+1)).obj).truncated_of_fibres
  intro q
  have k : Pasting.Truncated ((d.base f (topGlobe (n+1)).obj).fibre (label (decode q))) :=
    ((topRim n).atPair f (raise (decode q))).truncated (h (decode q))
  rw [label_decode] at k
  exact @k

theorem total_iff : Pasting.Truncated (total a) ↔
    ∀ p : TopPair N, Pasting.Truncated (stratum a p) :=
  ⟨fun h p => stratum_zero a p h,total_zero a⟩

end
end WeakUnits.Theta.TopPair
