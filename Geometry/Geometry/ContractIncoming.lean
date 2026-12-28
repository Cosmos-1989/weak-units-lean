module
public import Geometry.TerminalCentre

@[expose] public section

/-! # Contractibility of the arrow fibre for any fixed directed contraction -/

namespace WeakUnits.Geometry.Localization.TerminalPrism
open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Tamsamani (Delta)
open Large (encode decode simplex delta)
open Joyal.Alternating (cut cut_comp cut_map)
open Joyal.Prism (atPoint endAt stamp)
open Rectangular (pairVertices MappingSpace Maps Fixed evaluateSimplex evaluate_fixed)
variable {X Y : SSet.{1}} {x t : X _⦋0⦌} {n k : ℕ}

open Rectangular (classified classifying evaluate_classifying)
variable (p : TerminalPrism X t) (x : X _⦋0⦌)

theorem classified_value {P : SSet.{1}} {f : Δ[1] ⊗ P ⟶ X}
    (d : Fixed (ends X x t) f) {K : SSet.{1}} (u : K ⟶ P) :
    ((classified K (ends X x t)) (u ≫ classifying d)).val = Δ[1] ◁ u ≫ f := by
  change Δ[1] ◁ (u ≫ classifying d) ≫ _ = _
  rw [MonoidalCategory.whiskerLeft_comp,Category.assoc,evaluate_classifying]

theorem first_start :
    SSet.ι₀ ≫ classifying (first_fixed p x) = 𝟙 (incoming X x t) := by
  apply (classified _ (ends X x t)).injective
  apply Subtype.ext
  rw [classified_value,slide_start]
  rfl

theorem first_last :
    SSet.ι₁ ≫ classifying (first_fixed p x) = SSet.ι₁ ≫ classifying (last_fixed p x) := by
  apply (classified _ (ends X x t)).injective
  apply Subtype.ext
  rw [classified_value,classified_value,slide_middle]

theorem last_finish :
    SSet.ι₀ ≫ classifying (last_fixed p x) = forget _ ≫ p.chosen x := by
  apply (classified _ (ends X x t)).injective
  apply Subtype.ext
  rw [chosen,classified_value,classified_value,slide_finish]

theorem slide_path {K L : SSet.{1}} (f : K ⊗ Δ[1] ⟶ L) :
    Large.Path (SSet.ι₀ ≫ f) (SSet.ι₁ ≫ f) := by
  refine .rel _ _ ⟨⟨f,rfl,rfl,?_⟩⟩
  ext _ z
  exact False.elim z.1.property

theorem contraction :
    Large.Path (𝟙 (incoming X x t)) (forget _ ≫ p.chosen x) := by
  have a := slide_path (classifying (first_fixed p x))
  have b := slide_path (classifying (last_fixed p x))
  rw [first_start,first_last] at a
  rw [last_finish] at b
  exact .trans _ _ _ a (.symm _ _ b)

include p in
theorem contracts : Large.IsHomotopyEquivalence (forget (incoming X x t)) := by
  refine ⟨p.chosen x,contraction p x,?_⟩
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (p.chosen x ≫ forget _) (𝟙 Δ[0])]
  exact .refl _

end
end WeakUnits.Geometry.Localization.TerminalPrism
