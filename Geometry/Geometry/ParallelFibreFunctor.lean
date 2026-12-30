module
public import Geometry.ParallelFibreAction

@[expose] public section

/-! # The actual globe fibres and their inclusion as a natural transformation -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
open SSet
open Prescribed (globe)
variable {P Q R : Index}

def send (w : P ⟶ Q) : domain P.input P.ends ⟶ domain Q.input Q.ends :=
  (attached_map (attached P) (attached Q) w.val w.property).choose

theorem insert_natural (w : P ⟶ Q) :
    insert P ≫ (spaces.map w.val).app (globe 3) = send w ≫ insert Q :=
  (attached_map (attached P) (attached Q) w.val w.property).choose_spec

def fibres : Index ⥤ SSet.{0} where
  obj P := domain P.input P.ends
  map w := send w
  map_id P := by
    apply (cancel_mono (insert P)).mp
    rw [← insert_natural,Category.id_comp]
    change insert P ≫ (spaces.map (𝟙 P.input)).app _ = _
    rw [spaces.map_id,NatTrans.id_app,Category.comp_id]
  map_comp {P Q R} w v := by
    apply (cancel_mono (insert R)).mp
    rw [← insert_natural,Category.assoc,← insert_natural,← Category.assoc,← insert_natural]
    exact congrArg (fun a => insert P ≫ a.app (globe 3)) (spaces.map_comp w.val v.val)

def summands : fibres ⟶ basePoint ⋙ spaces ⋙ (CategoryTheory.evaluation _ SSet.{0}).obj (globe 3) where
  app := insert
  naturality _ _ w := (insert_natural w).symm

def intoGlobe : fibres ⟶ basePoint ⋙ targets ⋙ (CategoryTheory.evaluation _ SSet.{0}).obj (globe 3) :=
  summands ≫ Functor.whiskerLeft basePoint (Functor.whiskerRight right _)

theorem subcomplex (P : Index) :
    intoGlobe.app P = (complex (label P.input) P.ends.pair).ι :=
  attached_proj (attached P)

theorem fibre_map (w : P ⟶ Q) :
    fibres.map w ≫ (complex (label Q.input) Q.ends.pair).ι =
      (complex (label P.input) P.ends.pair).ι ≫ w.val.hom.right.app (globe 3) :=
  (congrArg (fibres.map w ≫ ·) (subcomplex Q).symm).trans
    ((intoGlobe.naturality w).trans (congrArg (· ≫ w.val.hom.right.app (globe 3)) (subcomplex P)))

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
