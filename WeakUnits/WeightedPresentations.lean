module
public import WeakUnits.ActiveFibre
public import WeakUnits.DimensionPreserving
public import WeakUnits.LocalPairAttachment

@[expose] public section

/-! # The presentation of a fixed principal label including all collapsed sections -/
namespace WeakUnits.Theta.Weights
open Site Collapse Attachment
noncomputable section
variable {n : Nat} {N : SetPre (theta n)} {A : Part N}
  (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
  {x y : (theta n).Obj}

abbrev earlier (r : N.obj (topGlobe n).obj) := W.principal.grading.old r
abbrev expanded (r : N.obj (topGlobe n).obj) := W.principal.grading.single r

def presentation (p : Fibre N r) : Fresh (W.earlier r) where
  src := p.shape
  label := W.principal.lift p.label (p.outside W a)
  out := (W.principal.fresh _).mpr (p.outside W a)

theorem proper_piece (p : Fibre N r) :
    cut (W.earlier r) (W.presentation a p).label = (Support.thetaSystem n).proper p.shape :=
  Part.ext fun f => (W.principal.boundary _ (p.outside W a) p.nd f).trans
    ((Support.thetaSystem n).proper_iff f).symm

theorem proper_iff (p : Fibre N r) (f : (theta n).hom x p.shape) :
    (W.earlier r).has ((W.expanded r).res f (W.presentation a p).label) ↔
      ¬ (Support.thetaSystem n).active f :=
  W.principal.boundary _ (p.outside W a) p.nd f

theorem new_total (i : Fresh (W.earlier r)) : total (X := N) i.label.val = r :=
  ((W.principal.fresh i.label).mp i.out).2

structure Reduction (i : Fresh (W.earlier r)) where
  base : Fibre N r
  quotient : (theta n).hom i.src base.shape
  split : Split quotient
  factors : N.res quotient base.label = i.label.val

def reduce (i : Fresh (W.earlier r)) : W.Reduction i := by
  let f := decompose (S := Support.thetaSystem n) (X := N) i.label.val
  let y := f.choose
  let p := f.choose_spec.choose
  let b := f.choose_spec.choose_spec.choose
  have d : Split p ∧ Nondegenerate (Support.thetaSystem n) N b ∧ N.res p b = i.label.val :=
    f.choose_spec.choose_spec.choose_spec
  have h : total (X := N) b = r :=
    (total_active b (active_of_split _ d.1)).symm.trans
      ((congrArg (total (X := N)) d.2.2).trans (W.new_total i))
  exact ⟨⟨y,b,d.2.1,h⟩,p,d.1,d.2.2⟩

end
end WeakUnits.Theta.Weights
