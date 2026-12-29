module
public import Geometry.ChosenEnrichedNerve

@[expose] public section

/-! # Localization and comparison to the Tamsamani target without adjoining a marking direction -/
namespace WeakUnits.Geometry.Localization.Recursive
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (truncated)
open Cells.Native.Globular
open Cells.Native.Globular.Replacement.Chosen
variable {n : ℕ} {Z : Tamsamani.Space.{1} 1}

open Tamsamani.Recursive.Essential (sets)
open Replacement.Chosen (recursiveChoice)

variable (R : Choice 4)

theorem theorem_1_2 :
    ∃ f : Tamsamani.Hom (CSS.presentation (Cells.Native.Globular.source 4)) (spaceOfModels 4),
      Homotopic ((base R).comp f) (realized R) ∧ Invertible f ∧
      ∀ g : Tamsamani.Hom _ (spaceOfModels 4), Homotopic ((base R).comp g) (realized R) →
        Homotopic g f :=
  (original R).compare (presents R complete_theta)

theorem corollary_15_2 :
    ∃ (f : Tamsamani.Hom (spaceOfModels 4) (CSS.presentation (sets.{0} 4)))
      (g : Tamsamani.Hom (CSS.presentation (sets.{0} 4)) (spaceOfModels 4)),
      Homotopic ((realized R).comp f) (toTam R) ∧
      Homotopic ((toTam R).comp g) (realized R) ∧
      Homotopic (Tamsamani.Hom.id _) (f.comp g) ∧
      Homotopic (Tamsamani.Hom.id _) (g.comp f) := by
  have a := presents R complete_theta
  have b := along_presents R (toSets 4) Cells.Native.Globular.corollary_15_2
    (MG.presents (MG.tam_ids 4))
  obtain ⟨f,h,_,_⟩ := a.compare b
  obtain ⟨g,k,_,_⟩ := b.compare a
  exact ⟨f,g,h,k,a.reflect a.complete ((h.post g).trans k).symm,
    b.reflect b.complete ((k.post f).trans h).symm⟩

theorem all_targets (d : CSS.Complete Z) :
    let S := recursiveChoice 4
    Invertible (pull S Z) ∧
    Invertible (MG.markedPre (accepts S Z d)) ∧
    Presents (dk S) (realized S) :=
  ⟨marked_mapping _ d.fibrant,mapping_test _ complete_theta d,presents _ complete_theta⟩

end
end WeakUnits.Geometry.Localization.Recursive
