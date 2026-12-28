module
public import WeakUnits.ThetaWalkingExtension

@[expose] public section

/-! # Equivalence of the two completeness criteria on small simplicial spaces -/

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

theorem theta_of (d : Complete (read S)) : CompleteSegal (n := 1) S := by
  have k : Theta.SegalFibrant support S := by
    have v : InjectiveFibrant (present (read S)) := injective d.1
    let i := project (S := S) (X := read S) (Hom.id _)
    let j := decode (S := S) (A := read S) (Hom.id _)
    refine ⟨?_,fun x => (spine_iff x.len S).mp (d.2.1 x.len)⟩
    intro A B a m t u
    obtain ⟨g,e⟩ := v a m t (u.thenMap i)
    exact ⟨g.thenMap j,congrArg (fun w => Transform.thenMap w j) e⟩
  have q : CSS.Complete (high S) := d.up
  refine ⟨k,⟨⟨(saturated_iff k).mp (MG.saturation q),?_⟩,True.intro⟩⟩
  intro x v
  exact (weak_iff (S := S)).mp
    ((MG.Universal.coherent_iff q).mp (Groupoid.coherent k v))

theorem complete_iff (S : Pre (theta 1)) :
    Complete (read S) ↔ CompleteSegal (n := 1) S :=
  ⟨theta_of,small_complete⟩

theorem present_iff (X : Space.{0} 1) :
    CompleteSegal (n := 1) (present X) ↔ Complete X :=
  ⟨fun d => retract_complete (encode (Transform.id (present X))) (identify X) rfl
    (small_complete d),fun d => theta_of (complete_present d)⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
