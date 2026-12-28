module
public import WeakUnits.StrictRepresentable
public import WeakUnits.TopPairLabels
public import WeakUnits.PointLabels

@[expose] public section

/-! # The lower nerve of the top globe corepresents parallel pairs -/

namespace WeakUnits.Theta.UniversalPair
open Site Collapse
noncomputable section
variable {n m : Nat} {N M : SetPre (theta n)} {X Y : Pre (theta (n+1))}

abbrev skeleton (n : Nat) :=
  (yo (C := theta (n+1)) (topGlobe (n+1)).obj).pull (Reduction.top n).i

def presentation (n : Nat) : PresentationByCategory (skeleton n) :=
  Strings.Representable.skeleton (topGlobe (n+1)).obj

def generator (n : Nat) : TopPair (skeleton n) where
  side := (topRim n).face
  agree f h := ((topRim n).meet ((Reduction.top n).i.map f) ((Reduction.top n).i.map f)).mpr
    ⟨rfl,fun w => h ((GlobeFaces.include_active n f).mp w)⟩

abbrev Sides (K : SetPre (theta (n+1))) :=
  ParallelPair (Support.thetaSystem (n+1)) ((Reduction.top n).i.obj (topGlobe n).obj) K

variable {K : SetPre (theta (n+1))}

def evaluate (u : NatMap (skeleton n) (K.pull (Reduction.top n).i)) : Sides K :=
  (topRim n).pair ((thetaBasis n).up u)

def extend (p : Sides K) : NatMap (skeleton n) (K.pull (Reduction.top n).i) :=
  (thetaBasis n).down ((topRim n).bound p)

theorem evaluate_extend (p : Sides K) : evaluate (extend p) = p := by
  unfold evaluate extend
  rw [Basis.up_down,Rim.pair_bound]

theorem extend_evaluate (u : NatMap (skeleton n) (K.pull (Reduction.top n).i)) :
    extend (evaluate u) = u := by
  unfold evaluate extend
  rw [Rim.bound_pair]
  exact NatMap.ext fun t => (thetaBasis n).down_up u t

theorem evaluate_side (u : NatMap (skeleton n) (K.pull (Reduction.top n).i)) (e) :
    (evaluate u).side e = u.app ((generator n).side e) :=
  (thetaBasis n).down_up u _

theorem extend_side (p : Sides K) (e) :
    (extend p).app ((generator n).side e) = p.side e :=
  (evaluate_side _ _).symm.trans (congrArg (fun v => v.side e) (evaluate_extend p))

theorem determined {u v : NatMap (skeleton n) (K.pull (Reduction.top n).i)}
    (h : ∀ e, u.app ((generator n).side e) = v.app ((generator n).side e)) : u = v := by
  have eq : evaluate u = evaluate v :=
    ParallelPair.ext fun e => (evaluate_side u e).trans ((h e).trans (evaluate_side v e).symm)
  exact (extend_evaluate _).symm.trans ((congrArg extend eq).trans (extend_evaluate _))

end
end WeakUnits.Theta.UniversalPair
