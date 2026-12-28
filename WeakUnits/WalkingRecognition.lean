module
public import WeakUnits.RezkLocalization
public import WeakUnits.VerticalRetracts

@[expose] public section

/-! # Recognizing completeness by the identity components and the walking edge -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1}

open Pin (arrow evStart atStart project)

theorem walking_complete (d : Spinal Z) (a : Lands (units Z) (arrow Z))
    (s : Invertible (source Z)) : CSS.Complete Z := by
  have j : Invertible (restrict atStart Z) :=
    ⟨restrict (project origin.obj) Z,
      by rw [show (restrict atStart Z).comp (restrict (project origin.obj) Z) = Hom.id _ from
        congrArg (fun i => restrict i Z) Pin.toStart]; exact .refl _,
      by rw [show (restrict (project origin.obj) Z).comp (restrict atStart Z) = Hom.id _ from
        congrArg (fun i => restrict i Z) Pin.back]; exact .refl _⟩
  have h : Invertible (evStart Z) := (Pin.gate_of d a).invertible.comp s
  have t : evStart Z = ((restrict (incl origin) Z).comp
      (restrict atStart Z)).comp (evaluateRow Z 0) :=
    congrArg (Hom.comp (restrict Pin.walk Z)) (eval_act Z (Delta.point 0)).symm
  rw [t] at h
  obtain ⟨v,l,r⟩ := j.cancel_right ((Pin.eval_inv 0 Z).cancel_right h)
  exact (CSS.tests Z).mpr ⟨d.1,d.2,(d.1.restriction origin).trivial v (fun x => l.pre x) r.symm⟩

theorem walking_iff (Z : Space.{1} 1) :
    CSS.Complete Z ↔ Spinal Z ∧ Lands (units Z) (arrow Z) ∧ Invertible (source Z) :=
  ⟨fun d => ⟨spinal d,Pin.arrow_lands d,(saturation d).invertible⟩,
   fun h => walking_complete h.1 h.2.1 h.2.2⟩

end
end WeakUnits.Rezk.Kan.MG
