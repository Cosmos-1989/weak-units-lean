module
public import WeakUnits.FibreChange

@[expose] public section

/-! # The initial globe of a subdivision category, including degenerate top sections -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
namespace Fibre
variable {n : Nat} {N : SetPre (theta n)} {r : N.obj (topGlobe n).obj}

theorem globe_exists (r : N.obj (topGlobe n).obj) :
    ∃ p : Fibre N r, (Support.thetaSystem n).globe p.shape := by
  obtain ⟨x,f,b,h,k,e⟩ := decompose (S := Support.thetaSystem n) (X := N) r
  have w : total (X := N) b = r :=
    (total_active b (active_of_split _ h)).symm.trans
      ((congrArg (fun a => total (X := N) a) e).trans (total_self _))
  exact ⟨⟨x,b,k,w⟩,thetaSplitGlobe n h (topGlobe n).globe⟩

def principalGlobe (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) : Fibre N r :=
  (globe_exists (N := N) r).choose

theorem globe_property : (Support.thetaSystem n).globe (principalGlobe N r).shape :=
  (globe_exists (N := N) r).choose_spec

theorem globe_unique (p : Fibre N r) :
    (Support.thetaSystem n).globe p.shape ↔ p = principalGlobe N r := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := total_globe h globe_property p.nd (principalGlobe N r).nd
      (p.over.trans (principalGlobe N r).over.symm)
    exact ext (Sigma.ext a b)
  rintro rfl
  exact globe_property

theorem globe_initial (k : Effective N) (p : Fibre N r)
    (h : (Support.thetaSystem n).globe p.shape) : (all N r).First p := by
  intro q
  change Fibre N r at q
  have u := thetaGlobeSplit n _ h ((topGlobe n).active _)
  obtain ⟨d,e,t⟩ := k.same ((k.check q.label).mpr q.nd) u ((k.check p.label).mpr p.nd)
    ((topGlobe n).arrow q.shape) (q.over.trans p.over.symm)
  exact ⟨d,active_tail ((topGlobe n).active _) (e.symm ▸ (topGlobe n).active _),t⟩

theorem first_globe (k : Effective N) : (all N r).First (principalGlobe N r) :=
  globe_initial k _ globe_property

theorem proper_iff_ne_principal (p : Fibre N r) : p.Proper ↔ p ≠ principalGlobe N r :=
  not_congr (globe_unique p)

theorem principal_size : (Support.thetaSystem n).size (principalGlobe N r).shape = degree N r :=
  (reduced (thetaGlobeSplit n _ globe_property ((topGlobe n).active _))
    (principalGlobe N r).nd (principalGlobe N r).over).symm

end Fibre
end
end WeakUnits.Theta
