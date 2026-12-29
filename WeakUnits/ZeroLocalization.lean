module
public import WeakUnits.ZeroComponents

@[expose] public section

/-! # Two-sided localization at dimension zero for both realizations -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
open Rezk.Kan
open Ordinary (Relative RelFun)
open Tamsamani.Zero (Bij)
noncomputable section
namespace Ground
variable {A B D : Model 0}

open Ordinary (Change Zigzag DiagramInverses LocalizedInverses)
open Pasting (HEquiv)

theorem quotient_bijective (I : Type) :
    Bij (Pasting.discrete I).cls := by
  constructor
  · intro x y e
    exact (Pasting.onDiscrete (id : I → I)).connected (Quotient.exact e)
  exact fun c => Quotient.exists_rep c

def includePoints : Change forget (realization.follow components) where
  val A := (Pasting.discrete (carrier A)).cls
  weak A := quotient_bijective (carrier A)
  natural _ := rfl

theorem back : Zigzag (RelFun.identity (source 0)) (realization.follow choose) := by
  have w := (Zigzag.step includePoints).post embed
  rw [reverse] at w
  exact w

theorem diagrams : DiagramInverses realization choose :=
  ⟨fun _ u => back.pre u,Zigzag.step project⟩

theorem marked_diagrams : DiagramInverses (Globular.realization 0) choose := by
  have c := Zigzag.step comparison
  exact ⟨fun _ u => (back.join (c.post choose).rev).pre u,
    (Zigzag.step project).join (c.pre choose).rev⟩

theorem laws : Rezk.WeakLaws (source 0) where
  compose {a b c f g} u v := by
    apply iso.reflects
    rw [forget.mul]
    exact Tamsamani.Zero.sets_laws.compose (forget.weak _ u) (forget.weak _ v)
  cancel {a b c f g} u v := by
    have r := forget.weak _ v
    rw [forget.mul] at r
    exact iso.reflects _ (Tamsamani.Zero.sets_laws.cancel (forget.weak _ u) r)

theorem inverses : LocalizedInverses realization choose :=
  diagrams.localize_both laws (Theory.model_laws (truncated 0).contains)
    (identities 0) (MG.globular_ids 0)

theorem marked_inverses : LocalizedInverses (Globular.realization 0) choose :=
  marked_diagrams.localize_both laws (Theory.model_laws (truncated 0).contains)
    (identities 0) (MG.globular_ids 0)

end Ground
end
end WeakUnits.Cells.Native.Globular
