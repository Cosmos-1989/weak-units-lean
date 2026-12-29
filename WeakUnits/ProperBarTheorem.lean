module
public import WeakUnits.BarCoreInclusion

@[expose] public section

/-! # The proper-part lemma by homotopy colimits of cores and representables -/
namespace WeakUnits.Theta.Support
open Site Ordinary Bar
open Pasting (Simp Map Arrow)
noncomputable section
namespace Boundary
variable {C : Cat} {S : Support C} {x y z : C.Obj}

open Pasting (TrivialFibration HEquiv KanFibration)
open Positive
variable (ng : ¬ S.globe z) {T : Pre C}

def evaluation (D : Cover S z) := (augmentation D).thenMap D.total.embed.const

theorem triangle :
    (barMap ng).thenMap (evaluation (allFaces S z)) = evaluation (faceCores ng) := rfl

theorem via_cores (k : SegalFibrant S T) :
    HEquiv ((evaluation (faceCores ng)).into T) :=
  (HEquiv.of_trivial ((Entire.Segal.on_part _ T).mpr (k.core z))).comp
    (into (faceCores ng) k.injective)

/-- First compare the two homotopy colimits. The summandwise core tests give
a trivial fibration of coherent cones. Then cancel the proper augmentation. -/
theorem lemma_5_1 (ng : ¬ S.globe z) (k : SegalFibrant S T) :
    TrivialFibration ((S.proper z).embed.const.into T) := by
  have t : HEquiv (((evaluation (allFaces S z)).into T).thenMap ((barMap ng).into T)) :=
    via_cores ng k
  have e : HEquiv ((evaluation (allFaces S z)).into T) :=
    HEquiv.cancel_right (HEquiv.of_trivial (on_bar ng k)) t
  intro Z U V i
  exact (KanFibration.trivial_iff
    (Entire.kan (f := (S.proper z).embed.const) (fun _ _ _ _ h => Subtype.ext h) k.injective)).mpr
    (HEquiv.cancel_right (into (allFaces S z) k.injective) e) i

theorem segal (ng : ¬ S.globe z) :
    ∀ x, HEquiv ((Entire.Segal.map S (S.proper z).embed.const).val x) :=
  (Entire.Segal.detects _ _).mp fun _ k => HEquiv.of_trivial (lemma_5_1 ng k)

theorem completed {n : Nat} {t : (theta n).Obj} (h : ¬ (thetaSystem n).globe t) :
    Realization.Pointwise (Realization.Completion.map ((thetaSystem n).proper t).embed.const) :=
  (Realization.Completion.detects _).mp fun _ k => HEquiv.of_trivial (lemma_5_1 h k.fibrant)

end Boundary
end
end WeakUnits.Theta.Support
