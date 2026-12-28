module
public import Geometry.CylinderFamilySquares
public import Geometry.SkeletonTransport
public import Geometry.DiagramsOfModels
public import Geometry.SmallInternalHom

@[expose] public section

/-! # Equivalences for arbitrary coproducts and the exact marked product criterion -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Family
variable (F : I → PositiveDiagram n)

theorem complete_iso {U V : Full (theta n)} (e : U ≅ V) (k : Complete U) : Complete V :=
  ((Presented.completeTheta n).invariant e.hom k.1 (Skeleton.fibrant_iso e k.1)
    (fun x => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv (point_iso e x.unop)))).mp k

theorem complete_sum : Complete (∐ completedAt F) :=
  complete_iso (sumIso F) ((complete_iff _).mpr (Coproduct.complete (tags F)))

theorem complete_product : Complete (∏ᶜ completedAt F) :=
  complete_iso (prodIso F) ((complete_iff _).mpr (Product.complete (tags F)))

theorem sum_weak : pointwise _ (fromSum F) := by
  rw [sum_factor]
  refine (pointwise_fibrant _ (complete_sum F).1 (fixed (union F).marking)).mpr ?_
  intro x
  exact (point_iso (sumIso F).symm x).comp
    (((Coproduct.pointwise (tags F)) x).comp (point_iso (iso (union F).marking).symm x))

theorem prod_iff :
    pointwise _ (toProduct F) ↔ Realization.Pointwise (Product.compare (tags F)) := by
  rw [← prod_square]
  refine (pointwise_fibrant _ (fixed (tuple F).marking) (complete_product F).1).trans ?_
  constructor
  · intro w x
    exact Pasting.HEquiv.cancel_right (point_iso (prodIso F) x)
      (Pasting.HEquiv.cancel_left (point_iso (iso (tuple F).marking) x) (w x))
  intro w x
  exact (point_iso (iso (tuple F).marking) x).comp ((w x).comp (point_iso (prodIso F) x))

theorem prod_criterion :
    pointwise _ (toProduct F) ↔ succeeds (productMarks (tags F))
      (productMap (fun i => Realization.insert (tags F i))) :=
  (prod_iff F).trans (Product.iff_succeeds _)

theorem power_criterion : Rect.Prolong.Tables.ProductCompatible (tags F) ↔
    ∀ (K : Type) (a : K → I), pointwise _ (toProduct (fun j => F (a j))) :=
  (Product.all _).trans (forall_congr' fun _ => forall_congr' fun a =>
    (prod_iff (fun j => F (a j))).symm)

end Family

end
end WeakUnits.Geometry.Sites.MarkedCompletion
