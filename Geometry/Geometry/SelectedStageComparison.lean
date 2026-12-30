module
public import Geometry.PrescribedSelectedMap

@[expose] public section

/-! # Identification of the prescribed map with the comparison from the successive realization -/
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
open RecognitionTest (ExactCells)
open Enrichment.Reconstruction.Selection (into_weak leg_weak)

theorem compare_map (j : Transform (original c t) (read X)) (h : Realization.Pointwise j) :
    ∃ f g, Comparison c t (fromBase c t j) f g := by
  obtain ⟨f,g,u⟩ := Enrichment.Reconstruction.Selection.represents (segal c) (top t) j h
  have k : Fibrant (base c t) := (fibrant_iff _).mpr
    ((source c t).val.complete .unit).fibrant.injective
  have l : Fibrant (result c t) := (values c t).1.1
  refine ⟨maps _ _ f,maps _ _ g,(pointwise_fibrant _ k c.1).mpr h,
    (pointwise_fibrant _ l c.1).mpr u.forward,(pointwise_fibrant _ c.1 l).mpr u.backward,
    same.mpr (Theta.Direct.Interval.related u.triangle),
    ⟨same.mpr (Theta.Direct.Interval.related u.left),
      same.mpr (Theta.Direct.Interval.related u.right)⟩,?_⟩
  intro f' z
  exact same.mpr (Theta.Direct.Interval.related (u.unique (readMap f')
    (Theta.Direct.Interval.of_related (segal c).fibrant.injective (same.mp z))))

theorem restriction_injective {f g : Enriched.target (data c t) ⟶ X}
    (e : component (toCylinder c t ≫ f) = component (toCylinder c t ≫ g)) :
    component f = component g := by
  have w : Realization.Pointwise (readMap (toCylinder c t)) := fun x =>
    (into_weak (segal c) (top t) x).comp
      (point_iso (iso (weakUnits (assembled c t))).symm x)
  exact same.mpr ((Entire.into_equiv w (segal c).fibrant.injective).one
    (same.mp e))

theorem compare_stages {j : Transform (original c t) (read X)} (w : Realization.Pointwise j) :
    ∃ f g, Comparison c t (fromBase c t j) f g ∧
      component (fromCylinder c t ≫ f) = component (realized c t j) := by
  obtain ⟨f,g,e⟩ := compare_map c t j w
  refine ⟨f,g,e,restriction_injective c t ?_⟩
  rw [commutes,← Category.assoc,factor]
  exact e.triangle

end
end WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
