module
public import WeakUnits.DeltaRows
public import WeakUnits.JointIndexFree
public import WeakUnits.HigherFrames

@[expose] public section

/-! # Mapping-space extension for simplicial diagrams from all cross-row tests -/

namespace WeakUnits.Theta.Positive.Rect
open Site Indexed
open Pasting (Map Simp Arrow TrivialFibration)
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp)
noncomputable section
variable {C : Cat} {X Y Z : Pre (delta C)} {a b m n : Nat}
namespace Rows

open SmallObject Entire

theorem extend (k : InjectiveFibrant Z) (i : Transform X Y)
    (l : ∀ a b, TrivialFibration ((laneMap i b).into (lane Z a))) :
    Extends i Z := by
  intro f
  obtain ⟨w,e⟩ := Enriched.lift (indexed i) (injective k) l (indexed f)
  refine ⟨join w,Transform.ext fun x _ s => ?_⟩
  exact congrArg (fun d : Change (view X) (view Z) => ((d.val x.1).val x.2).app s) e

theorem enriched (k : InjectiveFibrant Z) (i : Transform X Y) (j : Mono i)
    (l : ∀ a b, TrivialFibration ((laneMap i b).into (lane Z a))) :
    TrivialFibration (i.into Z) := by
  apply Frame.criterion i j
  intro m
  apply extend k
  intro a b
  exact Frame.valid (laneMap i b) (fun x => j (b,x))
    (Indexed.JointSite.Free.at_index (injective k) a) (l a b) m

end Rows
end
end WeakUnits.Theta.Positive.Rect
