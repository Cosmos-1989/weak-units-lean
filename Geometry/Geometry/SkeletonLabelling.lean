module
public import Geometry.CollapseRestriction

@[expose] public section

/-! # Computing the right extension of an arbitrary lower diagram and its labelling -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

variable (b : Basis d H) (h : Theta.FullyFaithful H.i)
variable {F G : Pre D}

def lowerComparison (b : Basis d H) (h : Theta.FullyFaithful H.i) (F : Pre D) :
    simplicial (d.right (F.pull H.r)) ≅ (ran H.i).obj (simplicial F) :=
  comparison b _ ≪≫ (ran H.i).mapIso (Collapse.recoverLower h (simplicial F)).symm

theorem lower_fac (a : Transform F (X.pull H.i)) :
    transform (d.map (H.extend a)) ≫ (comparison b X).hom =
      (lowerComparison b h F).hom ≫ (ran H.i).map (transform a) := by
  erw [comparison_natural,Collapse.extended h a,(ran H.i).map_comp (Collapse.recoverLower h (simplicial F)).inv (transform a)]
  exact (Category.assoc _ _ _).symm

theorem restrict_map (u : Transform F G) :
    transform ((H.push u).pull H.i) ≫ (Collapse.recoverLower h (simplicial G)).inv =
      (Collapse.recoverLower h (simplicial F)).inv ≫ transform u :=
  Collapse.natural h (transform u)

theorem lower_natural (u : Transform F G) :
    transform (d.map (H.push u)) ≫ (lowerComparison b h G).hom =
      (lowerComparison b h F).hom ≫ (ran H.i).map (transform u) := by
  change _ ≫ ((comparison b (G.pull H.r)).hom ≫
    (ran H.i).map (Collapse.recoverLower h (simplicial G)).inv) =
    ((comparison b (F.pull H.r)).hom ≫
    (ran H.i).map (Collapse.recoverLower h (simplicial F)).inv) ≫ _
  have eq := congrArg (ran H.i).map (restrict_map h u)
  erw [Functor.map_comp,Functor.map_comp] at eq
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun v => v ≫ (ran H.i).map
    (Collapse.recoverLower h (simplicial G)).inv) (comparison_natural b (H.push u))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg
    (fun v => (comparison b (F.pull H.r)).hom ≫ v) eq).trans (Category.assoc _ _ _).symm)

def labels (b : Basis d H) (h : Theta.FullyFaithful H.i) (a : Transform F (X.pull H.i)) :
    simplicial (d.fixed (H.extend a)) ⟶ (ran H.i).obj (simplicial F) :=
  transform (d.skeleton (H.extend a)) ≫ (lowerComparison b h F).hom

theorem square (a : Transform F (X.pull H.i)) :
    IsPullback (transform (d.forget (H.extend a))) (labels b h a)
      (unit H.i (simplicial X)) ((ran H.i).map (transform a)) := by
  apply (fixed_square d (H.extend a)).of_iso (Iso.refl _) (Iso.refl _)
    (lowerComparison b h F) (comparison b X)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (unit_comparison b X).trans (Category.id_comp _).symm
  · exact lower_fac b h a

end
end WeakUnits.Geometry.Sites.Skeleton
