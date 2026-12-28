module
public import WeakUnits.AssignedFibrancy

@[expose] public section

/-! # Boundary labels at a top globe are exactly parallel pairs on the lower site -/

namespace WeakUnits.Theta.TopPair
open Site Collapse Pasting
noncomputable section
variable {n k m : Nat} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))

abbrev Higher (N : SetPre (theta n)) :=
  ParallelPair (Support.thetaSystem (n+1)) ((Reduction.top n).i.obj (topGlobe n).obj)
    (N.pull (Reduction.top n).r)

abbrev Boundary (N : SetPre (theta n)) :=
  Label ((height (n+1)).sk (topGlobe (n+1)).obj) (N.pull (Reduction.top n).r)

def descend (p : Higher N) : TopPair N where
  side e := (Reduction.restricted (Reduction.inclusion n) N).inv.app (p.side e)
  agree := by
    intro x f k
    let r := (Reduction.restricted (Reduction.inclusion n) N).inv
    exact (r.natural f (p.side false)).symm.trans
      ((congrArg r.app (p.agree ((Reduction.top n).i.map f)
        (fun h => k ((GlobeFaces.include_active n f).mp h)))).trans (r.natural _ _))

theorem descend_raise (p : TopPair N) : descend (raise p) = p :=
  ParallelPair.ext fun e => (Reduction.restricted (Reduction.inclusion n) N).left (p.side e)

theorem raise_descend (p : Higher N) : raise (descend p) = p :=
  ParallelPair.ext fun e => (Reduction.restricted (Reduction.inclusion n) N).right (p.side e)

def label (p : TopPair N) : Boundary N := (topRim n).bound (raise p)
def decode (q : Boundary N) : TopPair N := descend ((topRim n).pair q)

theorem decode_label (p : TopPair N) : decode (label p) = p :=
  (congrArg descend ((topRim n).pair_bound (raise p))).trans (descend_raise p)

theorem label_decode (q : Boundary N) : label (decode q) = q :=
  (congrArg (topRim n).bound (raise_descend ((topRim n).pair q))).trans ((topRim n).bound_pair q)

theorem raise_natural (g : NatMap N M) (p : TopPair N) :
    raise (p.map g) = (raise p).map (g.pull (Reduction.top n).r) :=
  ParallelPair.ext fun e => (g.natural ((Reduction.top n).counit _) (p.side e)).symm

theorem label_natural (g : NatMap N M) (p : TopPair N) :
    label (p.map g) = (label p).post (g.pull (Reduction.top n).r) := by
  apply (topRim n).pair_one
  unfold label
  rw [(topRim n).pair_bound,(topRim n).pair_post,(topRim n).pair_bound,raise_natural]

end
end WeakUnits.Theta.TopPair
