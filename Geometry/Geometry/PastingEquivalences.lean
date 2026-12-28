module
public import Geometry.SegalPresheaves

@[expose] public section

/-! # Mapping and realization tests for the comparison on an attached skeleton -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Theta.Positive
namespace PastingStep
variable {n : ℕ} {U V : Full (theta n)}

abbrev segal (n : ℕ) := SegalSpace.presentation (Support.thetaSystem n)
abbrev complete := Presented.completeTheta

structure Tested (a : U ⟶ V) : Prop where
  mono : CategoryTheory.Mono a
  lifting : ∀ T, (segal n).models T → Small.Trivial (pre a T)
  deformation : ∀ T, (segal n).models T →
    Fibrewise.Universal (SSet.toTop.map (pre a T)).hom
  segalTest : SegalSpace.equivalences (Support.thetaSystem n) a
  saturated : (complete n).tested a
  afterSegal : pointwise (theta n) ((segal n).replacement.map a)
  afterCompletion : pointwise (theta n) ((complete n).replacement.map a)
  realizedSegal : ∀ i, Standard.Equivalence (((segal n).replacement.map a).app i)
  realizedCompletion : ∀ i, Standard.Equivalence (((complete n).replacement.map a).app i)

theorem tested {a : U ⟶ V} (h : NerveStep.LocalComparison (readMap a)) : Tested a := by
  have s : SegalSpace.equivalences (Support.thetaSystem n) a :=
    (SegalSpace.detects _ _).mpr h.segal
  have c := SegalSpace.completion s
  have p := (SegalSpace.replacement_test _ _).mp s
  have q := ((complete n).detect _).mp c
  have ht (T) (k : (segal n).models T) :
      Pasting.TrivialFibration ((readMap a).into (read T)) :=
    (h.mapping _ ((SegalSpace.local_iff _ T).mp k)).1
  exact ⟨(mono_iff _).mpr h.mono,fun T k => (Small.trivial_iff _).mpr (ht T k),
    fun T k => Fibrewise.universal (ht T k),s,c,p,q,
    fun i => Small.weak_realization _ (p i),fun i => Small.weak_realization _ (q i)⟩

end PastingStep
end
end WeakUnits.Geometry.Sites
