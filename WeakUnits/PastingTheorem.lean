module
public import WeakUnits.GeneratorFaces
public import WeakUnits.TrivialFibrations

@[expose] public section

/-! # Mapping-space form of the pasting theorem on Θ₄

Each comparison is the map out of the pushout of the lower skeleton
and the generating globes. On mapping simplicial sets into an injectively
fibrant Segal target it is a trivial fibration. In particular it admits
a section and a simplicial contraction over the base. -/
namespace WeakUnits.Theta
open Site
variable {C : Cat} {S : Support C} {T : Pre C}

/-- The local lifting presentation. The core is the union of inert
globes. Core restriction is tested as a trivial Kan fibration. -/
structure SegalFibrant (S : Support C) (T : Pre C) : Prop where
  injective : InjectiveFibrant T
  core : ∀ z, Pasting.TrivialFibration (restrictMap T (top (S.core z)))

theorem SegalFibrant.locality (f : SegalFibrant S T) : S.Segal T :=
  fun z => (exact_mapping (top (S.core z))).mpr (f.core z)

theorem SegalFibrant.proper (f : SegalFibrant S T) (z) (h : ¬ S.globe z) :
    Pasting.TrivialFibration (restrictMap T (top (S.proper z))) := by
  apply (exact_mapping _).mp
  exact S.proper_test T (Moving.of_injective f.injective)
    (fun x A k => by
      have eq : A = S.core x := Part.ext fun g => (k g).trans (S.core_iff g).symm
      rw [eq]
      exact f.locality _) z h _ (fun a => S.proper_iff a)

variable {n : Nat} {L H : SetPre (theta n)} {I : Type} {z : (theta n).Obj}
    {A B : Part H} {U : Pre (theta n)}

theorem SegalTest.trivial (h : SegalTest A B) (k : Below A B)
    (f : SegalFibrant (Support.thetaSystem n) U) :
    Pasting.TrivialFibration (restrictMap U k) :=
  (exact_mapping _).mp (h (Descent.of_injective f.injective)
    (Moving.of_injective f.injective) f.locality)

/-- A monic comparison with a fibrewise simplicial contraction in each
local mapping space. The section is stationary throughout the homotopy. -/
def StrongComparison (s : NerveStep L H I z) :=
  (∀ x, Function.Injective (@s.comparison.app x)) ∧
    ∀ {U : Pre (theta n)}, SegalFibrant (Support.thetaSystem n) U →
      Pasting.TrivialFibration (restrictMap U (top s.domain)) ∧
      Nonempty (Pasting.Contraction (restrictMap U (top s.domain)))

theorem NerveStep.strong (s : NerveStep L H I z) : StrongComparison s := by
  refine ⟨s.monic,?_⟩
  intro U f
  have t : Pasting.TrivialFibration (restrictMap U (top s.domain)) :=
    SegalTest.trivial s.tested _ f
  exact ⟨t,t.contracts⟩

end WeakUnits.Theta

namespace WeakUnits.Rewriting.Computad
open Theta Site
variable {P : Rules} {Z : Three P} (C : Computad Z)

/-- The three monic attachments on the common four-dimensional site. -/
theorem pasting :
    StrongComparison C.first ∧ StrongComparison C.second ∧ StrongComparison C.third :=
  ⟨C.first.strong,C.second.strong,C.third.strong⟩

end WeakUnits.Rewriting.Computad
