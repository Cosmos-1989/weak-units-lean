module
public import WeakUnits.GlobularLocalization

@[expose] public section

/-! # Equivalences on the complete Segal presentations of recursive towers -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Positive
noncomputable section
open Rect.Multi (truncated four realizeFour)
open Tamsamani.Coordinates (discretize)
open Tamsamani.Coordinates.Completion (toTam)
open Tamsamani.Recursive.Essential (sets)
open Ordinary (RelFun)
open Rezk.Kan (MG.Equivalence)
open FourNerve (toTower)

open Rezk.Kan
open Rezk.Kan.MG (Ids Presents standard globular_ids folded_ids tam_ids)

theorem identities (n) : Ids (source n) := by
  intro x
  apply (reflects _).mp
  rw [(realization n).one]
  exact globular_ids n _

theorem complete_theta : Invertible (CSS.induced (realization 4)) :=
  (standard _ (identities _) (globular_ids _)).mpr theorem_1_2

theorem complete_folded : Invertible (CSS.induced (folded 4)) :=
  (standard _ (identities _) (folded_ids _)).mpr folded_localization

theorem complete_sets : Invertible (CSS.induced (toSets 4)) :=
  (standard _ (identities _) (tam_ids _)).mpr corollary_15_2

open MG (ordinary onOrdinary)

theorem theta_presentations {A B : Tamsamani.Space.{1} 1}
    {i : Tamsamani.Hom (ordinary (source 4)) A} {j : Tamsamani.Hom (ordinary (truncated 4).source) B}
    (u : Presents i) (v : Presents j) :
    ∃ g : Tamsamani.Hom A B, Homotopic (i.comp g) ((onOrdinary (realization 4)).comp j) ∧ Invertible g :=
  theorem_1_2.induced u v

theorem set_presentations {A B : Tamsamani.Space.{1} 1}
    {i : Tamsamani.Hom (ordinary (source 4)) A} {j : Tamsamani.Hom (ordinary (sets 4)) B}
    (u : Presents i) (v : Presents j) :
    ∃ g : Tamsamani.Hom A B, Homotopic (i.comp g) ((onOrdinary (toSets 4)).comp j) ∧ Invertible g :=
  corollary_15_2.induced u v

end
end WeakUnits.Cells.Native.Globular
