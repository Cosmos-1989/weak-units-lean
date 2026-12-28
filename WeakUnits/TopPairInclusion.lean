module
public import WeakUnits.TopPairCoproduct

@[expose] public section

/-! # The class of the coproduct injection gives the prescribed top cell -/

namespace WeakUnits.Theta.TopPair
open Site Collapse Pasting
noncomputable section
variable {n k m : Nat} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))

private def span (p : TopPair N) (q : Higher N) :=
  SimpIso (((height (n+1)).base (K := N.pull (Reduction.top n).r)
    ((Reduction.top n).extend a) (topGlobe (n+1)).obj).fibre (label p))
      ((topRim n).fibre T (q.image ((Reduction.top n).extend a)))

private theorem read_at (p : TopPair N) (q : Higher N)
    (h : (topRim n).pair (label p) = q)
    (t : ((topRim n).fibre T (q.image ((Reduction.top n).extend a))).obj k) :
    let i : span a p q := Eq.mp (congrArg (span a p) h)
      ((topRim n).identify (K := N.pull (Reduction.top n).r) ((Reduction.top n).extend a) (label p))
    Pair.left (i.inv.app t).val = t.val := by
  subst q
  rfl

theorem include_eq (p : TopPair N) :
    includeAt a p =
      ((topRim n).atPair (K := N.pull (Reduction.top n).r) ((Reduction.top n).extend a)
        (raise p)).inv.thenMap
        (((height (n+1)).base (K := N.pull (Reduction.top n).r) ((Reduction.top n).extend a)
          (topGlobe (n+1)).obj).embed (label p)) := by
  apply Map.ext
  intro k t
  let i := (topRim n).atPair (K := N.pull (Reduction.top n).r) ((Reduction.top n).extend a)
    (raise p)
  exact Pair.ext (read_at a p (raise p) ((topRim n).pair_bound _) t).symm
    (i.inv.app t).property.symm

theorem class_value (p : TopPair N) (c : (stratum a p).components) :
    (includeAt a p).components c = (realize a p c).val := by
  rw [include_eq]
  exact Quotient.inductionOn c fun _ => rfl

end
end WeakUnits.Theta.TopPair
