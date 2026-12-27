module
public import WeakUnits.FreeDimensions
public import WeakUnits.GlobeHeight

@[expose] public section

/-! # The principal arrow of a dimension-preserving presentation has the dimension of its shape -/

namespace WeakUnits.Theta
open Site Collapse
noncomputable section
namespace Dimension
variable {n : Nat} {X Y : SetPre (theta n)} {x y z : (theta n).Obj}

abbrev heightOf (n : Nat) (x : (theta n).Obj) :=
  degree (yo x) ((topGlobe n).arrow x)

theorem principal (k : Effective X) (a : X.obj x)
    (u : Nondegenerate (Support.thetaSystem n) X a) :
    degree X (total (X := X) a) = heightOf n x :=
  on_arrows (k _ u) _

theorem height_le (x : (theta n).Obj) : heightOf n x ≤ n :=
  (through_globe (X := yo x) _ (topGlobe n).globe).1

theorem active_tail {p : (theta n).hom x y} {q : (theta n).hom y z}
    (h : (Support.thetaSystem n).active p)
    (k : (Support.thetaSystem n).active ((theta n).mul p q)) :
    (Support.thetaSystem n).active q := by
  rw [(Support.thetaSystem n).active_iff,(Support.thetaSystem n).pre_active h q |>.1] at k
  exact ((Support.thetaSystem n).active_iff q).mpr k

theorem top_nd (x : (theta n).Obj) :
    Nondegenerate (Support.thetaSystem n) (yo x) ((topGlobe n).arrow x) ↔ Tall n x := by
  constructor
  · intro h
    cases n with
    | zero => trivial
    | succ n =>
      rw [tall_iff,Reduction.low_iff]
      rintro ⟨y,rfl⟩
      exact (tall_iff _ _).mp (top_tall _) ((Reduction.low_iff _ _).mpr (lower_domain _ h))
  intro k y p e b l
  change (theta n).hom y x at b
  change (theta n).mul p b = (topGlobe n).arrow x at l
  have a := active_tail (active_of_split _ e)
    (q := b) (l.symm ▸ (topGlobe n).active x)
  have w := (tall_iff n y).mpr (fun t => (tall_iff n x).mp k ((height n).active a t))
  exact Nat.le_of_eq (congrArg (Support.thetaSystem n).size
    (top_of_tall n y w (thetaSplitGlobe n e (topGlobe n).globe)).symm)

theorem top_size (n : Nat) : (Support.thetaSystem n).size (topGlobe n).obj = n :=
  (disk_top n) ▸ disk_size n n (Nat.le_refl _)

theorem height_eq (x : (theta n).Obj) : heightOf n x = n ↔ Tall n x :=
  (iff_of_eq (congrArg (fun a => heightOf n x = a) (top_size n).symm)).trans
    ((exact_iff (X := yo x) _).trans (top_nd _))

theorem total_nd (k : Effective X) (a : X.obj x)
    (u : Nondegenerate (Support.thetaSystem n) X a) :
    Nondegenerate (Support.thetaSystem n) X (total (X := X) a) ↔ Tall n x := by
  rw [← exact_iff,principal k _ u,top_size,height_eq]

theorem low_of_total (k : Effective X) (a : X.obj x)
    (u : Nondegenerate (Support.thetaSystem n) X a)
    (v : ¬ Nondegenerate (Support.thetaSystem n) X (total (X := X) a)) :
    (height n).low x :=
  Classical.byContradiction fun h => v ((total_nd k a u).mpr ((tall_iff n x).mpr h))

end Dimension
end
end WeakUnits.Theta
