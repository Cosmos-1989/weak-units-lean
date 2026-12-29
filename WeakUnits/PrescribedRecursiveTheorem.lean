module
public import WeakUnits.ObjectTupleUniqueness
public import WeakUnits.RecursiveLocalizationMap

@[expose] public section

/-! # The recursive localization with fixed strings, and its comparison with discrete Tamsamani objects -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {n : Nat} {A B D : Model n}
namespace Realized

theorem theorem_1_2 (P : Chosen 4) :
    let T := lift P
    Invertible T.sent ∧ MG.DK T.sent ∧
      (∀ A, T.sent.app (MG.objectOf (identities 4) A) =
        MG.objectOf (MG.globular_ids 4) (target P A)) ∧
      (∀ T' : Lift P, ∀ A B, Homotopic (T.action A B) (T'.action A B)) ∧
      ∀ {m : Nat} (x : Fin (m+1) → Model 4),
        Invertible (T.strings x) ∧ ∀ T' : Lift P, Homotopic (T.strings x) (T'.strings x) :=
  ⟨equivalence P,fully_faithful P,on_objects P,fun T' => (lift P).action_independent T',
    fun x => ⟨(lift P).tuple_test Globular.theorem_1_2 x,fun T' => (lift P).independent T' x⟩⟩

abbrev toDiscrete := (truncated 4).toFold.follow (Coordinates.discretize 4)

theorem discrete_equivalence : Invertible (CSS.induced toDiscrete) := by
  apply complete_theta.cancel_left
  rw [← CSS.compose]
  exact complete_sets

theorem to_discrete (P : Chosen 4) :
    Homotopic ((send P).comp (CSS.induced toDiscrete)) (CSS.induced (toSets 4)) := by
  have t := (lift P).compatible.symm.post (CSS.induced toDiscrete)
  rw [← CSS.compose] at t
  exact t

theorem corollary_15_2 (P : Chosen 4) :
    Invertible ((send P).comp (CSS.induced toDiscrete)) ∧
    Homotopic ((send P).comp (CSS.induced toDiscrete)) (CSS.induced (toSets 4)) ∧
    ∀ A : Model 4, ((send P).comp (CSS.induced toDiscrete)).app (MG.objectOf (identities 4) A) =
      MG.objectOf (MG.tam_ids 4) (toDiscrete.obj (target P A)) := by
  refine ⟨(equivalence P).comp discrete_equivalence,to_discrete P,fun A => ?_⟩
  exact (congrArg (fun x => (CSS.induced toDiscrete).app (p := MG.obj) (k := 0) x)
    (on_objects P A)).trans (MG.on_objects _ _ _ _)

end Realized
end
end WeakUnits.Cells.Native.Globular
