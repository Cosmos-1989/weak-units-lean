module
public import WeakUnits.CellwiseSection
public import WeakUnits.ComparisonFamilies
public import WeakUnits.DirectLocalization

@[expose] public section

/-! # Strict cells and complete four-fold diagrams before localization -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun DiagramInverses LocalizedInverses)
open Tamsamani (DetectsWeak)
open Theta.Positive.Rect
open Theta.Positive.Rect.Direct (models)
noncomputable section

open Theta.Positive.Rect.Multi (model_iff extension_iff truncated)

/-- The comparison is induced by the actual section of Theorem 1.2
and the functors comparing Θ₄ with the product of four simplices. -/
theorem realize_and_choose :
    DetectsWeak (realize.follow (truncated 4).toFold) ∧
    DetectsWeak ((truncated 4).fromFold.follow choose) ∧
    DiagramInverses (realize.follow (truncated 4).toFold) ((truncated 4).fromFold.follow choose) := by
  have a : DiagramInverses (truncated 4).toFold (truncated 4).fromFold :=
    ⟨fun _ u => .chain (truncated 4).source_chain u,
      .chain (truncated 4).target_chain (.identity _)⟩
  refine ⟨?_,?_,DiagramInverses.comp (F := realize) (G := choose)
    (U := (truncated 4).toFold) (V := (truncated 4).fromFold) theta_diagrams a⟩
  · intro A B f
    exact (model_iff (realize.obj A).property.1 (realize.obj B).property.1 (realize.map f)).trans
      (reflects.1 f)
  intro A B f
  exact (reflects.2 ((truncated 4).fromFold.map f)).trans
    (extension_iff A.property.1 B.property.1 f)

/-- Theorems 1.1 and 1.2 in the complete four-fold model. The maps p
from realized representatives can be taken natural up to homotopy.
Their inverses q work at every shape of the presheaf. -/
theorem presentation_diagrams :
    ∃ (F : RelFun source (models 4)) (G : RelFun (models 4) source),
      DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧
      ∃ (p : ∀ X, (models 4).Hom (F.obj (G.obj X)) X)
        (q : ∀ X, (models 4).Hom X (F.obj (G.obj X))),
        (∀ X, (models 4).weak (p X) ∧ (models 4).weak (q X)) ∧
        (∀ X t, Pasting.Homotopic (((p X).thenMap (q X)).val t) (Pasting.identity _) ∧
          Pasting.Homotopic (((q X).thenMap (p X)).val t) (Pasting.identity _)) ∧
        ∀ {X Y} (f : (models 4).Hom X Y) t,
          Pasting.Homotopic (((F.map (G.map f)).thenMap (p Y)).val t)
            (((p X).thenMap f).val t) := by
  have p : ∃ (F : RelFun source (models 4)) (G : RelFun (models 4) source),
      DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G := by
    rw [Direct.models_eq]
    exact ⟨_,_,realize_and_choose⟩
  obtain ⟨F,G,e,k,d⟩ := p
  obtain ⟨p,q,h,s⟩ := Direct.families d.2
  refine ⟨F,G,e,k,d,p.val,q.val,fun X => ⟨?_,?_⟩,fun X t => ⟨?_,?_⟩,?_⟩
  · exact (Direct.weak_iff (n := 4) (X := F.obj (G.obj X)) (Y := X) (p.val X)).mpr (p.equiv X)
  · exact (Direct.weak_iff (n := 4) (X := X) (Y := F.obj (G.obj X)) (q.val X)).mpr (q.equiv X)
  · exact Direct.component (p := (p.val X).thenMap (q.val X)) (q := Theta.Transform.id _) (h X) t
  · exact Direct.component (p := (q.val X).thenMap (p.val X)) (q := Theta.Transform.id _) (s X) t
  intro X Y f t
  exact Direct.component (p := (F.map (G.map f)).thenMap (p.val Y))
    (q := (p.val X).thenMap f) (p.natural f) t

end
end WeakUnits.Cells.Algebraic
