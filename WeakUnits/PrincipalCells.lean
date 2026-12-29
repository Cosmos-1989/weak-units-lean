module
public import WeakUnits.StrictLabelDimension
public import WeakUnits.InternalComputad
public import WeakUnits.AmbientSubdivisions

@[expose] public section

/-! # Principal strict three-functors and arbitrary arrows of the free computad -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
noncomputable section
variable (P : Internal.Computad)

abbrev Arrow := (description 3).Principal P.T

abbrev enter (r : P.Arrow) : P.partitions.Top := r

abbrev nerve := N (n := 3) P.T

def restriction : SetIso P.nerve P.partitions.nerve₃ :=
  Reduction.restricted (Reduction.inclusion 3) P.nerve

theorem effective : Dimension.Effective P.nerve :=
  Dimension.Effective.pull P.partitions.effective₃ P.restriction

/-- Projection to dimension three carries the total composite to
the total composite, including for the identity on a lower cell. -/
theorem principal_map (x : (theta 4).Obj) :
    (Reduction.top 3).r.map ((topGlobe 4).arrow x) =
      (topGlobe 3).arrow ((Reduction.top 3).r.obj x) := by
  apply thetaGlobeActiveEq 3 (topGlobe 3).globe _ ((topGlobe 3).active _)
  rw [← (Reduction.top 3).project_right]
  exact (GlobeFaces.lower_active _ _).mpr ((Support.thetaSystem _).active_mul
    ((topGlobe 4).active x) (active_of_split _ (Reduction.projection_split 3 x)))

theorem total_enter (x : (theta 4).Obj) (a : P.partitions.T.obj x) :
    total (X := P.partitions.T) a =
      P.enter (total (X := P.nerve) (x := (Reduction.top 3).r.obj x) a) :=
  congrArg (fun f => P.nerve.res f a) (principal_map x)

abbrev lower (r : P.Arrow) : P.partitions.Arrow₃ :=
  P.restriction.to.app (x := (topGlobe 3).obj) r

theorem lower_eq (r : P.Arrow) :
    P.lower r = (show P.partitions.Arrow₃ from r) :=
  (congrArg (fun f => P.nerve.res f r) disk₃_counit).trans (P.nerve.ident _)

theorem raised (r : P.Arrow) : P.partitions.ambient₃ (P.lower r) = P.enter r := by
  rw [P.lower_eq]
  exact (P.total_enter disk₃ r).trans (total_self (N := P.nerve) r)

theorem rigid (r : P.Arrow) : Fibre.Rigid P.nerve r :=
  Fibre.rigidity P.restriction rfl (P.partitions.rigid₃ (P.lower r))

theorem dimension (r : P.Arrow) (j : Nat) :
    (description 3).HasDimension r j ↔ Dimension.degree P.partitions.T (P.enter r) = j := by
  rw [(description 3).has_dimension_iff r (topGlobe 3).globe,← P.raised]
  exact iff_of_eq (congrArg (· = j) ((Ambient.raise_degree P.partitions.T (P.lower r)).trans
    (Description.degree_iso P.restriction (x := (topGlobe 3).obj) r)).symm)

end
end WeakUnits.StrictTower.Globes.Internal.Computad
