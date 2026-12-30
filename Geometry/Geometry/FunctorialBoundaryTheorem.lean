module
public import Geometry.ParallelCellAction
public import Geometry.RealizedClassFunctor

@[expose] public section

/-! # A single natural span and the natural homeomorphism on all labelled fibres -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
open SSet
open Prescribed (globe)
/-- This is a homeomorphism for the quotient topology on path components. -/
def realized : fibres ⋙ SSet.toTop ⋙ RealizedClasses.paths ≅ cellSets ⋙ TopCat.discrete :=
  Functor.isoWhiskerLeft _ RealizedClasses.comparison ≪≫
    Functor.isoWhiskerRight components TopCat.discrete

theorem equals_on_maps {P Q : Index} (w : P ⟶ Q)
    (c : ZerothHomotopy (SSet.toTop.obj (fibres.obj P))) :
    (realized.hom.app Q
      (Based.components (SSet.toTop.map (fibres.map w)).hom c) : Points Q).val =
      (Globes.cells 4 4).map (categories.map w.val)
        (realized.hom.app P c : Points P).val :=
  (congrArg (fun t : Points Q => t.val)
    (ConcreteCategory.congr_hom (realized.hom.naturality w) c)).trans
    (onCells_val w _)

theorem lemma_6_1 :
    (∀ P : Input, Conclusion (label P) ∧
      Result (label P) (categories.obj P).val (boundary P) (left.app P)) ∧
    base.hom ≫ left₃ = lowerIso.hom ∧ base.hom ≫ right₃ = inputs ∧
    (∀ {P Q : Index} (w : P ⟶ Q) (c : π₀ (fibres.obj P)),
      ((components.hom.app Q (mapπ₀ (fibres.map w) c)) : Points Q).val =
        (Globes.cells 4 4).map (categories.map w.val) (components.hom.app P c : Points P).val) ∧
    Nonempty (fibres ⋙ SSet.toTop ⋙ RealizedClasses.paths ≅ cellSets ⋙ TopCat.discrete) :=
  ⟨fun P => ⟨fixed_boundary (label P) (.recognize _ ((density 3).strict P.obj.left.val))
    P.property.1,formula_for (frames P).choose_spec⟩,
    base_left,base_right,fun w c => (on_classes w c).symm,⟨realized⟩⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
