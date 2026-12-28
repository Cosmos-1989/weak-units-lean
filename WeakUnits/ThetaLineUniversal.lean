module
public import WeakUnits.ThetaLineEquivalence
public import WeakUnits.CompleteReflector

@[expose] public section

/-! # A small complete Segal reflector universal in every target universe -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (Theta.wreath (theta 0))}

open Theta.Support (thetaSystem)
open Theta.Positive.Outer (one dom arr ob tri dom_one)
open TupleFrame (enlarge leave)
open Pasting.Degeneracy (inject)

open Theta.Positive (site)
open Theta.Positive.Boundary (closed)
open Theta.Positive.Outer (Tri cod legMap Inverse CompleteSegal)
open Theta.Strings (leg)
open Pasting.Arc (Rel)

open Theta.Positive.Realization

theorem read_universal (i : Transform S T)
    (h : ∀ R : Pre (theta 1), CompleteSegal (n := 1) R → TrivialFibration (i.into R)) :
    Universal (readMap i) := by
  intro V d
  have p := (present_iff V).mpr d
  exact retract_restriction (encode (Transform.id (present V))) (identify V) rfl _
    ((encode_restriction i (present V)).mpr (h _ p))

theorem encode_universal (i : Transform (present A) T)
    (h : ∀ R : Pre (theta 1), CompleteSegal (n := 1) R → TrivialFibration (i.into R)) :
    Universal (encode i) := by
  intro V d
  let R := present V
  let j := project (S := T) (X := read T) (Hom.id _)
  let s := decode (S := T) (A := read T) (Hom.id _)
  let e : Pasting.SimpIso ((present (read T)).maps R) (T.maps R) :=
    ⟨j.into R,s.into R,fun _ => rfl,fun _ => rfl⟩
  exact retract_restriction (encode (Transform.id R)) (identify V) rfl _
    ((restriction (encode i) R).mpr (TrivialFibration.seq e.trivial (h _ ((present_iff V).mpr d))))

abbrev reflector (X : Space.{0} 1) := read (Completion.obj (n := 1) (present X))
abbrev unit (X : Space.{0} 1) : Hom X (reflector X) :=
  encode (Completion.unit (n := 1) (present X))

theorem complete (X : Space.{0} 1) : Complete (reflector X) :=
  small_complete (Completion.complete (present X))

theorem mono (X : Space.{0} 1) : Mono (unit X) :=
  fun p => Completion.mono (present X) (line p.1)

theorem universal (X : Space.{0} 1) : Universal (unit X) :=
  encode_universal _ fun _ k => Completion.universal (present X) k

universe u

theorem all_targets (X : Space.{0} 1) {Z : Space.{u} 1} (d : Complete Z) :
    Trivial (Kan.restrict (unit X) Z) :=
  (universal X).trivial d

end Line

end
end WeakUnits.Rezk.Kan.Basis
