module
public import Geometry.LabelledStrictOutput

@[expose] public section

/-! # Strict skeleton coordinates for every object of the comma category -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
variable {B B' : (strict 3).Obj} {T U : Pre (theta 4)}
  (a : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
  (b : Transform (N (n := 3) B').const (U.pull (Reduction.top 3).i))
  (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T)
  (f' : SegalFibrant (Support.thetaSystem 4) U) (k' : (topRim 3).ZeroFibres U)
def point (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T) :
    Input :=
  ⟨⟨⟨B⟩,simplicial T,transform a⟩,(SegalSpace.local_iff _ _).mpr f,
    (zero_fixed (topRim 3) (simplicial T)).mpr k⟩

abbrev Frame (P : Input) := Low P.obj.left.val (categories.obj P).val

inductive Standard : ∀ P : Input, Frame P → Prop where
  | mk {B : (strict 3).Obj} {T : Pre (theta 4)}
      (a : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
      (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T) :
      Standard (point a f k) (skeleton a f k)

theorem frames (P : Input) : ∃ s : Frame P, Standard P s := by
  rcases P with ⟨⟨⟨A⟩,X,u⟩,l,h⟩
  obtain ⟨Y,rfl⟩ := ranges X
  obtain ⟨v,rfl⟩ := (transformations (N (n := 3) A).const (Y.pull (Reduction.top 3).i)).surjective u
  exact ⟨_,.mk v ((SegalSpace.local_iff _ _).mp l) ((zero_fixed (topRim 3) (simplicial Y)).mp h)⟩

theorem formula_for {P : Input} {s : Frame P} (d : Standard P s) :
    Result (label P) (categories.obj P).val s (left.app P) := by
  cases d with
  | mk a f k =>
    exact ⟨⟨Prescribed.below a,Prescribed.below_ambient a,below a f k⟩,
      weak a f k,trivial a f k,fun p => ⟨fibre a f k p,Prescribed.injection a p.pair,
        Prescribed.projection a p.pair,vertex a f k p⟩⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
