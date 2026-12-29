module
public import Geometry.ModelPresentations
public import Geometry.CanonicalSkeleton
public import Geometry.InertPastingTheorem

@[expose] public section

/-! # Theorem 1.3 in the three localized Mathlib model categories -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
open WeakUnits.Geometry.Sites.Recognition (model)
namespace PastingStep
variable {n : ℕ} {U V : Full (theta n)}

def TrivialIn (P : Presented (theta n)) (f : U ⟶ V) : Prop :=
  letI := model P
  Cofibration f ∧ WeakEquivalence f ∧
    ∀ {X Y : Full (theta n)} (p : X ⟶ Y), Fibration p → HasLiftingProperty f p

theorem trivial_in {P : Presented (theta n)} {f : U ⟶ V}
    (m : Mono f) (e : P.tested f) : TrivialIn P f :=
  ⟨(Recognition.left P _).mpr m,(Recognition.equivalences P _).mpr e,
    fun p h => (Recognition.fibration P p).mp h _ ⟨m,e⟩⟩

structure LocalCofibration (f : U ⟶ V) : Prop where
  segal : TrivialIn (PastingStep.segal n) f
  complete : TrivialIn (Presented.completeTheta n) f
  truncated : TrivialIn (Presented.topTheta n) f

theorem Tested.local_cofibration {f : U ⟶ V} (t : Tested f) : LocalCofibration f :=
  ⟨trivial_in t.mono t.segalTest,trivial_in t.mono t.saturated,
    trivial_in t.mono ((Recognition.tower n).2.2 _ t.saturated)⟩

open Theta.NerveStep
variable {I : Type} {A B : SetPre (theta n)} {z : (theta n).Obj} (s : NerveStep A B I z)

structure InModels : Prop where
  source : Result s
  chosen : LocalCofibration (comparison s)
  arbitrary : ∀ {T : Full (theta n)} {i : disks I z ⟶ T} {j : simplicial A.const ⟶ T}
    (w : IsPushout (boundary I z) (attach s) i j),
    LocalCofibration (w.desc (labels s) (includeOld s) (matchFaces s))

theorem in_models : InModels s :=
  ⟨result s,(canonical s).local_cofibration,fun w => ((result s).all w).local_cofibration⟩

open Rewriting
namespace Model
theorem theorem_1_3 {P : Rules} {Z : Three P} (C : Computad Z) :
    InModels C.first ∧ InModels C.second ∧ InModels C.third :=
  ⟨in_models _,in_models _,in_models _⟩
end Model

end PastingStep
end
end WeakUnits.Geometry.Sites
