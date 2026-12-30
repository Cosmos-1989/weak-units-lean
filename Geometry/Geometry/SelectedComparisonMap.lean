module
public import Geometry.SelectedRecursiveTheorem
public import Geometry.FamilyLabelFibres
public import Geometry.EnrichedInputLabels

@[expose] public section

/-! # Preserving the chosen comparison exactly under reassembly and completion -/
namespace WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open StrictTower.Globes.Boundary (Realized)
open Rewriting.Construction (Representative)
open Cells Cells.Native
open Enrichment.Reconstruction.Selection (strict input rebuilt stages leg Represents Realizes)
open Enrichment.Reconstruction (into out built)
open MarkedCompletion
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {X : Full (theta 4)} (c : Complete X) (t : Truncated X)

section
variable {n : ℕ} {Y : Full (theta n)} {P Q : Positive.Space (site n)}
    {A : Marking (Disks.globes n) P} {B : Marking (Disks.globes n) Q}

def along (u : Marking.Hom A B) (j : Transform (Realization.realize B) (read Y)) :
    completed A ⟶ Y :=
  (iso A).hom ≫ maps _ _ ((Realization.send u).thenMap j)

theorem along_label (u : Marking.Hom A B) (j : Transform (Realization.realize B) (read Y))
    {p : Mor Q (restrict (site n) (read Y))}
    (h : (Realization.insert B).seq (Positive.arrow (site n) j) = p) :
    FullCylinder.Extends A (u.map.seq p) (along u j) := by
  have a := congrArg (fun q => q.seq
    (Positive.arrow (site n) ((Realization.send u).thenMap j))) (identify_label A)
  have b := congrArg (fun q => q.seq (Positive.arrow (site n) j))
    (Realization.natural u)
  exact a.trans (b.trans (congrArg (fun q => u.map.seq q) h))

end

abbrev V := Representative.build (segal c).fibrant (top t)
abbrev source := strict (segal c) (top t)
abbrev assembled := rebuilt (segal c) (top t)
abbrev original := (source c t).val.real .unit

def fromBase (j : Transform (original c t) (read X)) : base c t ⟶ X :=
  maps _ _ j

def realized (j : Transform (original c t) (read X)) : Enriched.target (data c t) ⟶ X :=
  along (marked (out (source c t))) j

theorem commutes (j : Transform (original c t) (read X)) :
    toCylinder c t ≫ realized c t j = fromBase c t j := by
  unfold toCylinder realized along
  erw [Category.assoc,Iso.inv_hom_id_assoc]
  apply read_injective
  exact Enrichment.Reconstruction.Selection.restrict (segal c) (top t) j

theorem pointwise_realized {j : Transform (original c t) (read X)} (w : Realization.Pointwise j) :
    pointwise _ (realized c t j) :=
  Families.pointwise_comp (iso_pointwise _) ((pointwise_fibrant _ (original_fixed _) c.1).mpr
    (Enrichment.Reconstruction.Selection.comparison (segal c) (top t) j w))

def prescribed :=
  ((out (source c t)).read.onNerve.mor .unit).seq ((V c t).nativeLabel .unit)

theorem exact_labels {j : Transform (original c t) (read X)}
    (h : ((source c t).val.label .unit).seq (Positive.arrow (site 4) j) =
      (V c t).nativeLabel .unit) :
    FullCylinder.Extends (weakUnits (assembled c t)) (prescribed c t) (realized c t j) :=
  along_label (marked (out (source c t))) j h

end
end WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
