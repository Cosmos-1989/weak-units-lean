module
public import WeakUnits.ParallelPairNerve

@[expose] public section

/-! # Labellings of the free lower pair are exactly pairs in the target -/

namespace WeakUnits.Theta.UniversalPair
open Site Collapse
noncomputable section
variable {n m : Nat} {N M : SetPre (theta n)} {X Y : Pre (theta (n+1))}

abbrev Label (X : Pre (theta (n+1))) :=
  Transform (skeleton n).const (X.pull (Reduction.top n).i)

def value (u : Label X) : Sides (X.level 0) :=
  TopPair.labelled (generator n) u

def choose (p : Sides (X.level 0)) : Label X :=
  NatMap.fromVertices (X := X.pull (Reduction.top n).i) (extend p)

theorem value_side (u : Label X) (e) :
    (value u).side e = (u.val (topGlobe n).obj).app (m := 0) ((generator n).side e) :=
  TopPair.labelled_side (generator n) u e

theorem value_choose (p : Sides (X.level 0)) : value (choose p) = p := by
  apply ParallelPair.ext
  intro e
  exact (value_side _ e).trans
    (((X.pull (Reduction.top n).i).obj _).constant_zero _ |>.trans (extend_side p e))

theorem one : Function.Injective (value (X := X)) := by
  intro u v e
  have h : u.level 0 = v.level 0 :=
    determined (K := X.level 0) fun i => (value_side u i).symm.trans
      ((congrArg (fun p => p.side i) e).trans (value_side v i))
  exact (u.fromVertices_level).symm.trans ((congrArg (NatMap.fromVertices
    (X := X.pull (Reduction.top n).i) (K := skeleton n)) h).trans v.fromVertices_level)

theorem choose_value (u : Label X) : choose (value u) = u := one (value_choose _)

theorem natural (p : Sides (X.level 0)) (f : Transform X Y) :
    (choose p).thenMap (f.pull (Reduction.top n).i) =
      choose (p.map (f.level 0)) := by
  apply one
  rw [value_choose]
  apply ParallelPair.ext
  intro e
  exact (value_side _ e).trans (congrArg (f.val _).app
    ((value_side (choose p) e).symm.trans (congrArg (fun q => q.side e) (value_choose p))))

end
end WeakUnits.Theta.UniversalPair
