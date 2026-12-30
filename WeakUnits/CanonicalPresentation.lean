module
public import WeakUnits.WeightedPresentations

@[expose] public section

/-! # Initiality of the split reduction, without uniqueness assumptions on arbitrary charts -/
namespace WeakUnits.Theta.Weights
open Site Collapse Attachment
noncomputable section
variable {n : Nat} {N : SetPre (theta n)} {A : Part N}
  (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
  {x y : (theta n).Obj}
namespace Reduction
variable {W} {i : Fresh (W.earlier r)} (b : W.Reduction i) {p : Fibre N r}
  (k : Dimension.Effective N)

theorem cancel {u v : (theta n).hom b.base.shape y}
    (e : (theta n).mul b.quotient u = (theta n).mul b.quotient v) : u = v := by
  obtain ⟨s,h⟩ := b.split
  have m := congrArg ((theta n).mul s) e
  rwa [← (theta n).assoc,← (theta n).assoc,h,(theta n).left,(theta n).left] at m

abbrev leg : (index (W.earlier r)).Hom i (W.presentation a b.base) :=
  ⟨b.quotient,Subtype.ext b.factors⟩

include k in
theorem refinement (f : (index (W.earlier r)).Hom i (W.presentation a p)) :
    ∃ u : (theta n).hom b.base.shape p.shape, (Support.thetaSystem n).active u ∧
      N.res u p.label = b.base.label ∧ (theta n).mul b.quotient u = f.val := by
  have l : N.res f.val p.label = N.res b.quotient b.base.label :=
    (congrArg Subtype.val f.property).trans b.factors.symm
  obtain ⟨u,e,q⟩ := same_collapse (thetaClosed n) (k p.label p.nd) b.split b.base.nd f.val l
  exact ⟨u,Fibre.active W a (p := b.base) (q := p) q,q,e⟩

def descend (f : (index (W.earlier r)).Hom i (W.presentation a p)) :=
  (b.refinement a k f).choose

theorem active (f : (index (W.earlier r)).Hom i (W.presentation a p)) :
    (Support.thetaSystem n).active (b.descend a k f) := (b.refinement a k f).choose_spec.1

theorem label (f : (index (W.earlier r)).Hom i (W.presentation a p)) :
    N.res (b.descend a k f) p.label = b.base.label := (b.refinement a k f).choose_spec.2.1

theorem factors_through (f : (index (W.earlier r)).Hom i (W.presentation a p)) :
    (theta n).mul b.quotient (b.descend a k f) = f.val := (b.refinement a k f).choose_spec.2.2

end Reduction
end
end WeakUnits.Theta.Weights
