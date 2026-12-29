module
public import Geometry.PresheafLiftTests
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Types.Monomorphisms
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

@[expose] public section

/-! # The first functorial weak factorization system on all simplicial presheaves -/
namespace WeakUnits.Geometry.Sites.Recognition
open CategoryTheory Limits Opposite MorphismProperty
open Theta
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I}

open WeakUnits.Geometry.Recognition

theorem closed (I : Theta.Cat) :
    (monomorphisms (Full I)).IsStableUnderCobaseChange := by
  unfold Full SSet
  rw [← functorCategory_monomorphisms,← functorCategory_monomorphisms]
  infer_instance

theorem cofibrations (I : Theta.Cat) :
    (generating I).rlp.llp = monomorphisms (Full I) := by
  have := permits (fun u : Panel I => seed u)
  have : HasSmallObjectArgument.{0} (generating I) := this
  have := closed I
  have : IsStableUnderTransfiniteComposition.{0} (monomorphisms (Full I)) := {}
  refine le_antisymm ?_ (by rw [right]; exact le_llp_rlp _)
  rw [llp_rlp_of_hasSmallObjectArgument]
  trans (transfiniteCompositions.{0} (coproducts.{0} (monomorphisms (Full I))).pushouts).retracts
  · exact retracts_monotone (transfiniteCompositions_monotone
      (pushouts_monotone (coproducts_monotone (below I))))
  simp

theorem first (I : Theta.Cat) :
    IsWeakFactorizationSystem (monomorphisms (Full I)) (monomorphisms (Full I)).rlp := by
  have h : IsWeakFactorizationSystem (generating I).rlp.llp (generating I).rlp :=
    wfs (fun u : Panel I => seed u)
  rwa [cofibrations,right] at h

theorem functorial (I : Theta.Cat) :
    HasFunctorialFactorization (monomorphisms (Full I)) (monomorphisms (Full I)).rlp := by
  have h : HasFunctorialFactorization (generating I).rlp.llp (generating I).rlp :=
    factorizations (fun u : Panel I => seed u)
  rwa [cofibrations,right] at h

end
end WeakUnits.Geometry.Sites.Recognition
