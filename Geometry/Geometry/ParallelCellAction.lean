module
public import Geometry.ParallelFibreFunctor

@[expose] public section

/-! # The action on components is induced by the strict four-functor -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
open SSet
open Prescribed (globe)
variable {P Q : Index} (w : P ⟶ Q)

theorem compare_vertices :
    (insert P ≫ (left.app P.input).app (globe 3)) ≫
        ((categories ⋙ nerve 4).map w.val).app (globe 3) =
      fibres.map w ≫ insert Q ≫ (left.app Q.input).app (globe 3) := by
  have h : (spaces.map w.val).app (globe 3) ≫ (left.app Q.input).app (globe 3) =
      (left.app P.input).app (globe 3) ≫ ((categories ⋙ nerve 4).map w.val).app (globe 3) :=
    NatTrans.congr_app (left.naturality w.val) (globe 3)
  rw [Category.assoc,← h,← Category.assoc,insert_natural,Category.assoc]
  rfl

theorem on_classes (c : π₀ (fibres.obj P)) :
    (Globes.cells 4 4).map (categories.map w.val) (cells P c).val =
      (cells Q (mapπ₀ (fibres.map w) c)).val := by
  induction c with
  | mk x =>
    have u := ConcreteCategory.congr_hom
      (NatTrans.congr_app (compare_vertices w) (op ⦋0⦌)) x
    refine (congrArg ((Globes.cells 4 4).map (categories.map w.val)) (reads P x).symm).trans ?_
    refine ((Globes.globular 4 4).post _ _).symm.trans ?_
    exact (congrArg (Globes.globular 4 4).read u).trans
      (reads Q ((fibres.map w).app _ x))

def onCells (c : Points P) : Points Q :=
  cells Q (mapπ₀ (fibres.map w) ((cells P).symm c))

theorem onCells_val (c : Points P) :
    (onCells w c).val = (Globes.cells 4 4).map (categories.map w.val) c.val := by
  unfold onCells
  erw [← on_classes,(cells P).apply_symm_apply]

def cellSets : Index ⥤ Type where
  obj := Points
  map w := ↾(onCells w)
  map_id P := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    apply Subtype.ext
    exact (onCells_val (𝟙 P) c).trans
      ((congrArg (fun t => (Globes.cells 4 4).map t c.val) (categories.map_id P.input)).trans
        ((Globes.cells 4 4).ident _))
  map_comp {P Q R} w v := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change onCells (w ≫ v) c = onCells v (onCells w c)
    apply Subtype.ext
    erw [onCells_val,onCells_val,onCells_val]
    exact (congrArg (fun t => (Globes.cells 4 4).map t c.val)
      (categories.map_comp w.val v.val)).trans ((Globes.cells 4 4).comp _ _ _)

def components : fibres ⋙ π₀Functor ≅ cellSets :=
  NatIso.ofComponents (fun P => (cells P).toIso) fun {P Q} f => by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    exact Subtype.ext ((on_classes f c).symm.trans (onCells_val f _).symm)

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
