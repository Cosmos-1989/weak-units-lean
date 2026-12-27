module
public import WeakUnits.ComparePushouts
public import WeakUnits.SegalPasting

@[expose] public section

/-! # The pasting comparison for any pushout, before and after localization -/

namespace WeakUnits.Theta
open Site
noncomputable section

namespace NerveStep
variable {C : Cat} {P Q : SetPre C} {I : Type}
variable {n : Nat} {L H : SetPre (theta n)} {z : (theta n).Obj}
    (s : NerveStep L H I z)
open Positive SmallObject
open Pasting (HEquiv TrivialFibration Contraction)

/-- The comparison is monic and inverted both by Segalification
and by complete Segal replacement. -/
structure LocalComparison {U V : Pre (theta n)} (f : Transform U V) : Prop where
  mono : Mono f
  mapping : ∀ T, SegalFibrant (Support.thetaSystem n) T →
    TrivialFibration (f.into T) ∧ Nonempty (Contraction (f.into T))
  segal : ∀ x, HEquiv ((Entire.Segal.map (Support.thetaSystem n) f).val x)
  complete : Realization.Pointwise (Realization.Completion.map f)

variable {U : Pre (theta n)}
    {i : Transform (copies I (yo z)).const U} {j : Transform L.const U}
    (w : Pushout (rims I z).const s.walls.const i j)

include w in
theorem comparison_of_pushout :
    ∃ f : Transform U H.const,
      i.thenMap f = s.globes.const.thenMap s.comparison.const ∧
      j.thenMap f = s.inc.const ∧
      (∀ g, i.thenMap g = s.globes.const.thenMap s.comparison.const →
        j.thenMap g = s.inc.const → g = f) ∧ LocalComparison f := by
  obtain ⟨q,p,a,b,k,l⟩ := w.identify s.pushout_presheaf
  let f := q.thenMap s.comparison.const
  have r : i.thenMap f = s.globes.const.thenMap s.comparison.const :=
    congrArg (fun v => Transform.thenMap v s.comparison.const) a
  have d : j.thenMap f = s.inc.const :=
    congrArg (fun v => Transform.thenMap v s.comparison.const) b
  have h (T) (v : SegalFibrant (Support.thetaSystem n) T) : TrivialFibration (f.into T) :=
    TrivialFibration.seq (s.mapping v) (Pushout.identify_maps k l T).trivial
  refine ⟨f,r,d,fun _ x y => w.unique (x.trans r.symm) (y.trans d.symm),
    ?_,fun T v => ⟨h T v,TrivialFibration.contracts (h T v)⟩,?_,?_⟩
  · exact fun x m => (s.monic x).comp (Pushout.identify_mono k x m)
  · exact (Entire.Segal.detects _ _).mp fun _ v => HEquiv.of_trivial (h _ v)
  exact (Realization.Completion.detects _).mp fun _ v => HEquiv.of_trivial (h _ v.fibrant)

/-- Quantification over the choice of pushout also includes the
concrete one exhibited by the subobject of the new skeleton. -/
def Pasting :=
  Pushout (rims I z).const s.walls.const s.globes.const s.base.const ∧
    ∀ {U : Pre (theta n)} (i : Transform (copies I (yo z)).const U) (j : Transform L.const U),
    Pushout (rims I z).const s.walls.const i j →
      ∃ f : Transform U H.const,
        i.thenMap f = s.globes.const.thenMap s.comparison.const ∧
        j.thenMap f = s.inc.const ∧
        (∀ g, i.thenMap g = s.globes.const.thenMap s.comparison.const →
          j.thenMap g = s.inc.const → g = f) ∧ LocalComparison f

theorem pasting : s.Pasting :=
  ⟨s.pushout_presheaf,fun _ _ h => s.comparison_of_pushout h⟩

end NerveStep
end
end WeakUnits.Theta

namespace WeakUnits.Rewriting.Computad
open Theta
variable {P : Rules} {Z : Three P} (C : Computad Z)

/-- Theorem 1.3 simultaneously on Θ₄. Each attachment is formed
in simplicial presheaves, with the prescribed lower nerve and the
coproduct of globe boundaries. -/
theorem theorem_1_3 :
    C.first.Pasting ∧ C.second.Pasting ∧ C.third.Pasting :=
  ⟨C.first.pasting,C.second.pasting,C.third.pasting⟩

end WeakUnits.Rewriting.Computad
