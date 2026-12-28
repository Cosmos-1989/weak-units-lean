module
public import Geometry.DiagramPiZero

@[expose] public section

/-! # Natural quotient onto the discrete diagram of Mathlib components -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

open SSet
variable {F G : Full C} {N : SetPre C}

def quotient (F : Full C) : F ⟶ simplicial (classes F).const :=
  fromDiagram F _ ((read F).toPi.thenMap (toClasses F).to.const)

theorem quotient_at (F : Full C) (x) :
    (quotient F).app x = Small.projection (F.obj x) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem quotient_natural (f : F ⟶ G) :
    f ≫ quotient G = quotient F ≫ transform (classesMap f).const := by
  apply (fromDiagram F _).symm.injective
  change ((readMap f).thenMap (read G).toPi).thenMap (toClasses G).to.const =
    (read F).toPi.thenMap ((toClasses F).to.seq (classesMap f)).const
  rw [← Transform.pi_square,← classes_natural]
  rfl

theorem quotient_trivial (h : ∀ i, Small.ZeroType (F.obj i)) (i) :
    Small.Trivial ((quotient F).app i) := by
  erw [quotient_at]
  exact h i

theorem quotient_weak (h : ∀ i, Small.ZeroType (F.obj i)) :
    pointwise C (quotient F) := by
  intro i
  erw [quotient_at]
  exact (Small.zero_projection (Small.zero_kan (h i))).mp (h i)

theorem quotient_surjective (F : Full C) (x : C.Obj) (t : (classes F).obj x) :
    ∃ s : ((read F).obj x).obj 0, ((readMap (quotient F)).val x).app s = t := by
  obtain ⟨s,e⟩ := π₀.mk_surjective (X := F.obj (op x)) t
  exact ⟨s,(Small.projection_vertex (K := F.obj (op x)) s).trans e⟩

def descend (v : F ⟶ simplicial N.const) : NatMap (classes F) N :=
  (toClasses F).inv.seq ((fromDiagram F N.const).symm v).descend

theorem descend_fac (v : F ⟶ simplicial N.const) :
    quotient F ≫ transform (descend v).const = v := by
  let a := (fromDiagram F N.const).symm v
  apply (fromDiagram F N.const).symm.injective
  rw [from_post]
  refine Eq.trans ?_ a.descend_eq
  exact Transform.ext fun x _ t => congrArg a.descend.app
    ((toClasses F).left (((read F).toPi.val x).app t))

theorem descend_unique (v : F ⟶ simplicial N.const) (u : NatMap (classes F) N)
    (e : quotient F ≫ transform u.const = v) : u = descend v := by
  have h := congrArg readMap (e.trans (descend_fac v).symm)
  apply NatMap.ext
  intro x t
  obtain ⟨s,rfl⟩ := quotient_surjective F x t
  exact congrArg (fun a => (Transform.val a x).app s) h

end
end WeakUnits.Geometry.Sites.Skeleton
