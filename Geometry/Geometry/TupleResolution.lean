module
public import Geometry.DerivedTupleFibre

@[expose] public section

/-! # Resolving a vertex tuple by the functorial model structure -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open WeakUnits.Geometry.Sites.Recognition (model acyclic)
open Presented (fibrantDiagrams)
variable {I : Theta.Cat} {A B : Full I} (Y : Full (delta I)) {m : ℕ}

variable (z : Tuple.Points (read Y) m)
open MorphismProperty (FunctorialFactorizationData)

def factoring (I : Theta.Cat) : letI := model (fibrantDiagrams I)
    FunctorialFactorizationData (trivialCofibrations (Full I)) (fibrations (Full I)) :=
  (Recognition.factorizations (fibrantDiagrams I)).nonempty_functorialFactorizationData.some

abbrev resolution := (factoring I).factorizationData (tuplePoint Y z)

abbrev resolvedFibre := pullback (evaluate Y m) (resolution Y z).p

theorem resolved (h : Fibrant Y) (M : Presented I) (r : M.models (fibre Y z)) :
    M.models (resolvedFibre Y z) ∧
    ∃ u : fibre Y z ⟶ resolvedFibre Y z,
      u ≫ pullback.fst _ _ = includeFibre Y z ∧
      u ≫ pullback.snd _ _ = terminal.from _ ≫ (resolution Y z).i ∧
      pointwise I u ∧ ∃ s, Inverse u s := by
  let := model (fibrantDiagrams I)
  let d := resolution Y z
  have h₀ : WeakEquivalence d.i := ((mem_trivialCofibrations_iff _).mp d.hi).2
  have h₁ : Fibration d.p := (fibration_iff _).mpr d.hp
  have t := (input Y m h).2.1
  have k : IsFibrant d.Z := isFibrant_of_fibration d.p
  have c : Fibration (pullback.snd (evaluate Y m) d.p) :=
    FibrantBaseChange.along _ (IsPullback.of_hasPullback _ _) (input Y m h).2.2
  have g := isFibrant_of_fibration (pullback.snd (evaluate Y m) d.p)
  obtain ⟨u,l,b,w,q⟩ := derived Y z h (IsPullback.of_hasPullback _ _) d.i d.fac h₀ h₁
  exact ⟨(M.pointwise_unit w ((Recognition.fibrant (fibrantDiagrams I) _).mp g)).mp
    (M.unit_weak r),u,l,b,w,q⟩

end
end WeakUnits.Geometry.Sites.InnerTuples
