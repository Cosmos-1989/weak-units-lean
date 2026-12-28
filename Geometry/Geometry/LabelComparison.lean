module
public import Geometry.LabelledPullback
public import Geometry.SkeletonTransport

@[expose] public section

/-! # The canonical pullback isomorphism and its naturality in both diagrams -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

variable {F G : Pre D}
variable (b : Basis d H) (h : Theta.FullyFaithful H.i)
variable (a : Transform F (X.pull H.i)) (c : Transform G (Y.pull H.i))

def datum (H : Reduction C D) (a : Transform F (X.pull H.i)) : Label H.i where
  left := simplicial F
  right := simplicial X
  hom := transform a

def identify (b : Basis d H) (h : Theta.FullyFaithful H.i) (a : Transform F (X.pull H.i)) :
    simplicial (d.fixed (H.extend a)) ≅ (datum H a).apex :=
  (square b h a).isoPullback

@[reassoc] theorem identify_ambient :
    (identify b h a).hom ≫ (datum H a).ambient = transform (d.forget (H.extend a)) :=
  (square b h a).isoPullback_hom_fst

@[reassoc] theorem identify_boundary :
    (identify b h a).hom ≫ (datum H a).boundary = labels b h a :=
  (square b h a).isoPullback_hom_snd

variable (u : Transform F G) (v : Transform X Y)
  (e : a.thenMap (v.pull H.i) = u.thenMap c)

def arrowOf (e : a.thenMap (v.pull H.i) = u.thenMap c) : datum H a ⟶ datum H c where
  left := transform u
  right := transform v
  w := by
    change transform u ≫ transform c = transform a ≫ transform (v.pull H.i)
    rw [compose,compose,e]

theorem change_labels (e : a.thenMap (v.pull H.i) = u.thenMap c) :
    transform (d.change _ _ (H.extend_square u v e)) ≫ labels b h c =
      labels b h a ≫ (ran H.i).map (transform u) := by
  unfold labels
  rw [← Category.assoc,compose,Height.change_lower,← compose,Category.assoc,
    lower_natural,Category.assoc]

theorem identify_natural (e : a.thenMap (v.pull H.i) = u.thenMap c) :
    transform (d.change _ _ (H.extend_square u v e)) ≫ (identify b h c).hom =
      (identify b h a).hom ≫ Label.change (arrowOf a c u v e) := by
  apply (datum H c).square.hom_ext
  · rw [Category.assoc,identify_ambient,Category.assoc,Label.change_ambient,identify_ambient_assoc]
    exact (compose _ _).trans ((congrArg transform (d.change_right _ _
      (H.extend_square u v e))).trans (compose _ _).symm)
  rw [Category.assoc,identify_boundary,Category.assoc,Label.change_boundary,
    identify_boundary_assoc]
  exact change_labels b h a c u v e

end
end WeakUnits.Geometry.Sites.Skeleton
