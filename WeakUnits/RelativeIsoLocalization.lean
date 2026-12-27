module
public import WeakUnits.RelativeIsomorphism
public import WeakUnits.LocalizationObjects

@[expose] public section

/-! # A strict change of relative category gives inverse restrictions on all inverting functor spaces -/
namespace WeakUnits.Rezk.Kan
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {F : RelFun C D}

namespace RelativeIso
variable (h : RelativeIso F)

open Tamsamani MG

theorem inverse_pull (Z : Space.{1} 1) :
    (MG.pull F Z).comp (MG.pull h.inverse Z) = Hom.id _ :=
  (MG.pull_comp _ _ _).symm.trans ((congrArg (fun G => MG.pull G Z) h.inv_forward).trans (MG.pull_id D Z))

theorem pull_inverse (Z : Space.{1} 1) :
    (MG.pull h.inverse Z).comp (MG.pull F Z) = Hom.id _ :=
  (MG.pull_comp _ _ _).symm.trans ((congrArg (fun G => MG.pull G Z) h.forward_inv).trans (MG.pull_id C Z))

include h

theorem localization : MG.Equivalence F := by
  intro Z _
  refine ⟨MG.pull h.inverse Z,?_,?_⟩
  · rw [h.inverse_pull]
    exact .refl _
  rw [h.pull_inverse]
  exact .refl _

theorem inverse_localization : MG.Equivalence h.inverse := by
  intro Z _
  refine ⟨MG.pull F Z,?_,?_⟩
  · rw [h.pull_inverse]
    exact .refl _
  rw [h.inverse_pull]
  exact .refl _

theorem cancel {G : RelFun D E} (e : MG.Equivalence (F.follow G)) : MG.Equivalence G :=
  fun k => Invertible.cancel_right (h.localization k) (e k)

end RelativeIso
end
end WeakUnits.Rezk.Kan
