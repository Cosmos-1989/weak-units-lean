module
public import Geometry.KanRightProper
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction

@[expose] public section

/-! # Left adjoints to evaluation preserve cofibrations and acyclic cofibrations -/
namespace WeakUnits.Geometry.Sites.Evaluation
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Presented (fibrantDiagrams)
noncomputable section
local instance modelForEvaluationCofibration : ModelCategory SSet.{0} := KanQuillen.model
variable {I : Theta.Cat} {A B E D : Full I} {X Y : SSet.{0}}

abbrev free (a : (Shape I)ᵒᵖ) := evaluationLeftAdjoint SSet.{0} a

set_option backward.isDefEq.respectTransparency false in
theorem at_point (a b : (Shape I)ᵒᵖ) (i : X ⟶ Y) :
    ((free a).map i).app b = Limits.Sigma.map
      (g := fun _ : a ⟶ b => X) (f := fun _ => Y)
      (fun _ => i) := by
  apply Limits.Sigma.hom_ext
  intro j
  rw [Limits.Sigma.ι_map]
  simp only [free,evaluationLeftAdjoint_map_app]
  rw [Limits.Sigma.ι_comp_desc]

theorem mono (a : (Shape I)ᵒᵖ) (i : X ⟶ Y) (h : Mono i) : Mono ((free a).map i) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro b
  rw [at_point]
  apply (KanQuillen.cofibration _).mp
  exact (cofibration_iff _).mpr (MorphismProperty.colimMap _
    (fun _ => (cofibration_iff i).mp ((KanQuillen.cofibration i).mpr h)))

theorem trivial (a : (Shape I)ᵒᵖ) (i : X ⟶ Y) (h : Small.Anodyne i) :
    pointwise I ((free a).map i) := by
  intro b
  rw [at_point]
  have t : trivialCofibrations SSet.{0} i := h
  apply (KanQuillen.weak _).mp
  apply ((mem_trivialCofibrations_iff _).mp ?_).2
  exact MorphismProperty.colimMap _ (fun _ => t)

end
end WeakUnits.Geometry.Sites.Evaluation
