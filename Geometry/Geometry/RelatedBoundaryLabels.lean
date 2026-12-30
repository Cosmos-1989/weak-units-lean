module
public import Geometry.LabelChangeComponents

@[expose] public section

/-! # Moving a labelling within its component fixes the entire lower nerve -/
namespace WeakUnits.Geometry.Sites.Skeleton.Prescribed
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Direct
noncomputable section
variable {n : ℕ} {N : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform N.const (U.pull (Reduction.top n).i))

variable (c : Transform N.const (T.pull (Reduction.top n).i))

structure OverLower (a : Transform N.const (T.pull (Reduction.top n).i))
    (b : Transform N.const (U.pull (Reduction.top n).i)) where
  iso : SetIso (nerve a) (nerve b)
  fixes : (lower a).to.seq (iso.to.pull (Reduction.top n).i) = (lower b).to

def OverLower.between {R : Pre (theta (n+1))} {p : Transform N.const (R.pull (Reduction.top n).i)}
    (i : OverLower p a) (j : OverLower p b) : OverLower a b where
  iso := i.iso.symm.trans j.iso
  fixes := by
    refine NatMap.ext fun {x} t => ?_
    have v := congrArg (fun r => NatMap.app (x := x) r t) i.fixes
    have w := congrArg (fun r => NatMap.app (x := x) r t) j.fixes
    exact (congrArg j.iso.to.app ((congrArg i.iso.inv.app v.symm).trans
      (i.iso.left ((lower p).to.app t)))).trans w

def endpoint (p : Transform N.const ((LabelPath.paths T).pull (Reduction.top n).i))
    (e : Fin 2) (w : p.thenMap ((LabelPath.endAt T e).pull (Reduction.top n).i) = a)
    (l : InjectiveFibrant (LabelPath.paths T)) (k : InjectiveFibrant T) :
    OverLower p a :=
  let r : p.thenMap ((LabelPath.endAt T e).pull (Reduction.top n).i) =
      (identity N).const.thenMap a := w.trans (Transform.ext fun _ _ _ => rfl)
  ⟨unchanged p a _ r l k (LabelPath.weak k e),unchanged_lower p a _ r l k (LabelPath.weak k e)⟩

theorem related (k : InjectiveFibrant T) (h : Positive.Related a c) : Nonempty (OverLower a c) := by
  obtain ⟨l,p,u,v⟩ := LabelPath.lift k ((Reduction.top n).restrict_injective k) h
  exact ⟨OverLower.between a c (endpoint a p 0 u l k) (endpoint c p 1 v l k)⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Prescribed
