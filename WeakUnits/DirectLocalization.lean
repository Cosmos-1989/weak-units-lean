module
public import WeakUnits.DirectComparison
public import WeakUnits.LocalizedInverses

@[expose] public section

/-! # Two-sided comparisons of both localizations in every dimension -/

namespace WeakUnits.Tamsamani
open Ordinary (Relative RelFun Change)
open Recursive.Essential (tupleSets tupleSets_eq)
open Theta.Positive.Rect.Direct (models models_eq)
noncomputable section

open Rezk Rezk.Kan
open Ordinary (Zigzag DiagramInverses LocalizedInverses)

theorem tuple_laws (n) : WeakLaws (tupleSets.{0} n) := by
  rw [tupleSets_eq]
  exact Coordinates.Completion.sets_laws n

theorem tuple_ids (n) : MG.Ids (tupleSets.{0} n) := by
  rw [tupleSets_eq]
  exact MG.tam_ids n

theorem direct_laws (n) : WeakLaws (models n) := by
  rw [models_eq]
  exact Coordinates.Completion.models_laws n

theorem direct_ids (n) : MG.Ids (models n) := by
  rw [models_eq]
  exact MG.folded_ids n

/-- Proposition 15.1. The two directions are compared by actual natural
zigzags, before applying either universal property of localization. -/
theorem proposition_15_1 (n : Nat) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧ VerticalEquivalence (nerveMap F) ∧
      VerticalEquivalence (nerveMap G) ∧ LocalizedInverses F G := by
  obtain ⟨F,G,p,q,⟨u⟩,_,_,⟨a⟩,⟨b⟩,⟨c⟩⟩ := proposition_diagrams n
  have l : Zigzag (.identity _) (F.follow G) := .step u
  have r : Zigzag (.identity _) (G.follow F) :=
    .join (.step a) (.join (.rev (.step b)) (.step c))
  have d : DiagramInverses F G := ⟨fun _ u => l.pre u,r⟩
  have a := tuple_laws n
  have b := direct_laws n
  exact ⟨F,G,p,q,relative_nerve a.compose b.compose l.global_chain r.global_chain,
    relative_nerve b.compose a.compose r.global_chain l.global_chain,
    d.localize_both a b (tuple_ids n) (direct_ids n)⟩

end
end WeakUnits.Tamsamani
