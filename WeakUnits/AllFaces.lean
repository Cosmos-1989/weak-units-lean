module
public import WeakUnits.GlobeFaces

@[expose] public section

/-! # Globe boundaries on every higher site -/
namespace WeakUnits.Theta.GlobeFaces
open Pasting Collapse

def endMap (e : Bool) : (theta 1).hom (theta 1).pt (topGlobe 1).obj :=
  includeArrow base (Cylinder.const (if e then 1 else 0) 0)

noncomputable def endpoints : GlobeFaces (Support.thetaSystem 1) (theta 1).pt (topGlobe 1).obj where
  face := endMap
  embedded e := by
    refine ⟨?_,fun i => Fin.elim0 i⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rfl
  misses e h := by
    cases e
    · exact Nat.zero_ne_one h.1.2
    exact Nat.one_ne_zero h.1.1
  cover := by
    intro X f h
    let a : Arrow (Shape.len X) 1 := Hom.outer f
    have k : ¬ Support.Ordinal.Active a := fun u => h ⟨u,fun _ _ _ => trivial⟩
    have c : a.last = 0 ∨ a.first = 1 := by
      have := a.last_le
      have := a.first_le
      unfold Support.Ordinal.Active at k
      omega
    rcases c with c|c
    · refine ⟨false,(theta 1).last X,horizontal_ext (Arrow.ext ?_)⟩
      intro i hi
      exact (Nat.eq_zero_of_le_zero (Nat.le_trans (a.high i hi) (Nat.le_of_eq c))).symm
    refine ⟨true,(theta 1).last X,horizontal_ext (Arrow.ext ?_)⟩
    intro i hi
    exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq c.symm) (a.low i hi)) (a.bound i hi)
  meet := by
    intro X f g
    constructor
    · intro e
      exact (Nat.zero_ne_one (congrArg
        (fun t : (theta 1).hom X (topGlobe 1).obj => (Hom.outer t).first) e)).elim
    rintro ⟨_,h⟩
    rw [(theta 1).unique f] at h
    exact (h ⟨⟨rfl,rfl⟩,fun _ j => Fin.elim0 j⟩).elim

noncomputable def highest : (n : Nat) → GlobeFaces (Support.thetaSystem (n+1))
    ((Reduction.top n).i.obj (topGlobe n).obj) (topGlobe (n+1)).obj
  | 0 => endpoints
  | n+1 => (highest n).next

theorem include_active (n : Nat) {x y} (f : (theta n).hom x y) :
    (Support.thetaSystem (n+1)).active ((Reduction.top n).i.map f) ↔
    (Support.thetaSystem n).active f := by
  induction n with
  | zero => exact iff_of_true ((Support.thetaSystem 1).active_id _) trivial
  | succ n ih =>
    exact and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun h => ih (Hom.inner f i j h))

theorem lower_active (n : Nat) {x y}
    (f : (theta (n+1)).hom x ((Reduction.top n).i.obj y)) :
    (Support.thetaSystem n).active ((Reduction.top n).toLower f) ↔
      (Support.thetaSystem (n+1)).active f := by
  rw [← Reduction.higher_active n,Reduction.higher]

variable {n : Nat} {z w : (theta n).Obj} (d : GlobeFaces (Support.thetaSystem n) z w)

noncomputable def raise : GlobeFaces (Support.thetaSystem (n+1))
    ((Reduction.top n).i.obj z) ((Reduction.top n).i.obj w) where
  face e := (Reduction.top n).i.map (d.face e)
  embedded e := Reduction.included_inert n (d.embedded e)
  misses e := fun h => d.misses e ((include_active _ _).mp h)
  cover := by
    intro x f h
    let H := Reduction.top n
    obtain ⟨e,g,t⟩ := d.cover (H.toLower f) (fun a => h ((lower_active n f).mp a))
    refine ⟨e,H.toHigher g,?_⟩
    rw [← H.higher ((theta _).mul _ _),H.target,H.lower,t,H.higher]
  meet := by
    intro x f g
    let H := Reduction.top n
    have inj {y} {p q : (theta (n+1)).hom x (H.i.obj y)} :
        p = q ↔ H.toLower p = H.toLower q :=
      ⟨congrArg H.toLower,fun e => (H.higher _).symm.trans ((congrArg H.toHigher e).trans (H.higher _))⟩
    rw [inj,H.target,H.target,d.meet,← inj,lower_active]

end WeakUnits.Theta.GlobeFaces
