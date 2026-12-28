module
public import WeakUnits.ThetaLineSpines
public import WeakUnits.VerticalRetracts

@[expose] public section

/-! # The two Segal conditions agree, including retracts and change of universe -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (theta 1)}

open Theta.Support (thetaSystem)

theorem segal_present (h : Segal X) : Theta.SegalFibrant support (present X) := by
  refine ⟨injective h.1,fun x => (spine_iff x.len (present X)).mp ?_⟩
  exact retract_restriction (identify X) (encode (Transform.id (present X))) rfl _ (h.2 x.len)

theorem complete_present (d : Complete X) : Complete (read (present X)) :=
  retract_complete (identify X) (encode (Transform.id (present X))) rfl d

theorem segal_iff (X : Space.{0} 1) :
    Theta.SegalFibrant support (present X) ↔ Segal X := by
  refine ⟨fun h => ?_,segal_present⟩
  have d := segal_of h
  exact ⟨(fibrant_iff _).mpr h.injective,fun m =>
    retract_restriction (encode (Transform.id (present X))) (identify X) rfl _ (d.2 m)⟩

theorem encode_restriction (i : Transform S T) (R : Pre (theta 1)) :
    Trivial (Kan.restrict (readMap i) (read R)) ↔ TrivialFibration (i.into R) := by
  let j (V : Pre (theta 1)) : Transform (present (read V)) V := decode (Hom.id _)
  let k (V : Pre (theta 1)) : Transform V (present (read V)) := project (Hom.id _)
  let f (V : Pre (theta 1)) : Pasting.SimpIso (V.maps R) ((present (read V)).maps R) :=
    ⟨(j V).into R,(k V).into R,fun _ => rfl,fun _ => rfl⟩
  refine (restriction _ _).trans ?_
  exact ⟨fun h => TrivialFibration.seq (TrivialFibration.seq (f T).trivial h) (f S).symm.trivial,
    fun h => TrivialFibration.seq (TrivialFibration.seq (f T).symm.trivial h) (f S).trivial⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
