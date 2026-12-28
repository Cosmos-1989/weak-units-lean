module
public import Geometry.SkeletonFibrations
public import Geometry.SmallKanFibrations

@[expose] public section

/-! # The chosen pullback is a pointwise pullback of Kan complexes along a fibration -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

open SSet HomotopicalAlgebra SSet.modelCategoryQuillen

theorem restrict_fibrant (H : Reduction C D) {F : Full C} (k : Fibrant F) :
    Fibrant (res H.i ⋙ F) :=
  (fibrant_iff _).mpr (H.restrict_injective ((fibrant_iff _).mp k))

theorem unit_kan (b : Basis d H) (F : Full C) (k : Fibrant F) (x) :
    Fibration ((unit H.i F).app x) := by
  obtain ⟨X,rfl⟩ := ranges F
  rw [← unit_comparison b X,NatTrans.comp_app]
  apply (fibration_iff _).mpr
  exact J.rlp.comp_mem _ _
    ((fibration_iff _).mp (Small.fibration (d.unit_fibration ((fibrant_iff _).mp k) x.unop)))
    (J.rlp_of_isIso ((comparison b X).hom.app x))

namespace Label
variable {i : Theta.Fun D C} (P : Label i) (x : (Sites.Shape C)ᵒᵖ)

theorem at_shape :
    IsPullback (P.ambient.app x) (P.boundary.app x)
      ((unit i P.right).app x) (((ran i).map P.hom).app x) :=
  P.square.map ((CategoryTheory.evaluation _ SSet.{0}).obj x)

structure FibrantSquare : Prop where
  pullback : IsPullback (P.ambient.app x) (P.boundary.app x)
    ((unit i P.right).app x) (((ran i).map P.hom).app x)
  apex : KanComplex (P.apex.obj x)
  ambient : KanComplex (P.right.obj x)
  boundary : KanComplex (((ran i).obj P.left).obj x)
  base : KanComplex (((ran i).obj (res i ⋙ P.right)).obj x)
  projection : Fibration (P.boundary.app x)
  unitMap : Fibration ((unit i P.right).app x)

theorem fibrant_square (b : Basis d H) (P : Label H.i) (l : Fibrant P.left)
    (k : Fibrant P.right) (x) : P.FibrantSquare x := by
  have f := unit_kan b _ k x
  exact ⟨P.at_shape x,Fibrant.values (apex_fibrant b P l k) x,k.values x,
    Fibrant.values (ran_fibrant H.i l) x,
    Fibrant.values (ran_fibrant H.i (restrict_fibrant H k)) x,
    (fibration_iff _).mpr (MorphismProperty.of_isPullback (P.at_shape x)
      ((fibration_iff _).mp f)),f⟩

end Label

end
end WeakUnits.Geometry.Sites.Skeleton
