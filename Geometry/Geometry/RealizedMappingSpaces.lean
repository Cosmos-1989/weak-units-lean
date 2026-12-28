module
public import Geometry.SourceMappingTriangles
public import Geometry.RealizedMorphisms

@[expose] public section

/-! # Localization mapping spaces for strict models and Tamsamani sets -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

open Cells Cells.Native
open Sites (Mapping component)
open Sites.Presented (topTheta)
open Multi.Global (completedInput truncatedGrid)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global
open SSet (π₀ mapπ₀)
open Large (raiseComponents)

theorem strict_mapping : (topTheta 4).Computes (Sites.realize 4) :=
  (topTheta 4).computes Sites.theorem_1_2.diagrams.localized.higher.infinity strict_full

theorem intrinsic_mapping : (topTheta 4).Computes Sites.intrinsic :=
  (topTheta 4).computes Sites.intrinsic_comparison.diagrams.localized.higher.infinity
    Sites.intrinsic_comparison.diagrams.localized.higher.ordinary.1

theorem grids_mapping (n : ℕ) : (truncatedGrid n).Computes (Multi.toSites n) :=
  (truncatedGrid n).computes (Multi.complete_comparison n).diagrams.localized.higher.infinity
    (Multi.complete_comparison n).diagrams.localized.higher.ordinary.1

theorem theta_grid_mapping (n : ℕ) : (truncatedGrid n).Computes (Sites.fold n) :=
  (truncatedGrid n).computes (Sites.fold_comparison n).diagrams.localized.higher.infinity
    (Sites.fold_comparison n).diagrams.localized.higher.ordinary.1

theorem tamsamani_mapping (n : ℕ) : (truncatedGrid n).Computes (completedInput n) := by
  refine (truncatedGrid n).computes ?_ (tamsamani_full n)
  rw [← Multi.Global.change_index]
  exact (((Multi.Global.inverse n).comp (Multi.forward (Multi.sites_iso n))).localize_both
    (Multi.tamsamani_laws n) (Sites.laws _) (Multi.tamsamani_ids n)
    (Sites.identities _)).infinity

theorem folded_mapping : (truncatedGrid 4).Computes (Sites.folded 4) :=
  (truncatedGrid 4).computes Sites.folded_comparison.diagrams.localized.higher.infinity
    Sites.folded_comparison.diagrams.localized.higher.ordinary.1

theorem strict_components (X Y : (Globular.source 4).Obj)
    (t : π₀ (HomSpace (C := Globular.source 4) X Y)) :
    mapπ₀ ((topTheta 4).toMapping (Sites.realize 4) X Y) t =
      raiseComponents _ (strictHom X Y (quasiHom (C := Globular.source 4) X Y t)) := by
  unfold strictHom Sites.Presented.sourceHom
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact strict_mapping.words strict_full X Y t

theorem tamsamani_components (n : ℕ) (X Y : (Multi.tamsamani n).Obj)
    (t : π₀ (HomSpace (C := Multi.tamsamani n) X Y)) :
    mapπ₀ ((truncatedGrid n).toMapping (completedInput n) X Y) t =
      raiseComponents _ (tamsamaniHom X Y (quasiHom (C := Multi.tamsamani n) X Y t)) := by
  unfold tamsamaniHom Sites.Presented.sourceHom
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (tamsamani_mapping n).words (tamsamani_full n) X Y t

end
end WeakUnits.Geometry.Localization
