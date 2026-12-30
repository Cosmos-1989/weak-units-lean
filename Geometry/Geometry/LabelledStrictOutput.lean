module
public import Geometry.LabelledStrictDiagrams

@[expose] public section

/-! # Functorial realization of the four-category and the projection to its nerve -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
def output (P : Input) : Realized (classes (spaces.obj P)) :=
  Globes.Boundary.realize _ (strict_classes (label P) P.property.1 P.property.2)

def categories : Input ⥤ StrictCat 4 where
  obj P := ⟨(output P).obj⟩
  map {P Q} w := (output P).map (output Q) (classesMap (spaces.map w))
  map_id P := by
    have h : classesMap (spaces.map (𝟙 P)) = (SetIso.refl (classes (spaces.obj P))).to := by
      rw [spaces.map_id]
      exact NatMap.ext fun x => SSet.mapπ₀_id_apply x
    exact (congrArg ((output P).map (output P)) h).trans (output P).map_id
  map_comp {P Q R} w v := by
    rw [spaces.map_comp,← classes_comp]
    exact ((output P).map_seq (output Q) (output R) _ _).symm

def left : spaces ⟶ categories ⋙ nerve 4 where
  app P := quotient _ ≫ transform (output P).iso.to.const
  naturality P Q w := by
    let t := classesMap (spaces.map w)
    have h : t.seq (output Q).iso.to = (output P).iso.to.seq
        ((StrictTower.shapes 4).map (categories.map w)) :=
      NatMap.ext fun x => ((output P).map_at (output Q) t x).symm
    erw [← Category.assoc,quotient_natural,Category.assoc,Category.assoc]
    exact congrArg (fun f => quotient (spaces.obj P) ≫ transform f.const) h

theorem fibre_formula {B : (strict 3).Obj} {X : Full (theta 4)}
    (u : simplicial (N (n := 3) B).const ⟶ res (Reduction.top 3).i ⋙ X)
    (f : SegalSpace.Local (Support.thetaSystem 4) X) (k : Sites.Truncated X) :
    let A := Globes.Boundary.realize _ (strict_classes u f k)
    ∃ s : Low B A.obj, Result u A.obj s
      (quotient (fixedBoundary u) ≫ transform A.iso.to.const) := by
  obtain ⟨Y,rfl⟩ := ranges X
  obtain ⟨v,rfl⟩ := (transformations (N (n := 3) B).const (Y.pull (Reduction.top 3).i)).surjective u
  have l := (SegalSpace.local_iff _ _).mp f
  have t := (zero_fixed (topRim 3) (simplicial Y)).mp k
  exact ⟨skeleton v l t,⟨Prescribed.below v,Prescribed.below_ambient v,below v l t⟩,
    weak v l t,trivial v l t,fun p => ⟨fibre v l t p,Prescribed.injection v p.pair,
      Prescribed.projection v p.pair,vertex v l t p⟩⟩

theorem formula (P : Input) :
    ∃ s : Low P.obj.left.val (categories.obj P).val,
      Result (label P) (categories.obj P).val s (left.app P) :=
  fibre_formula (label P) P.property.1 P.property.2

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
