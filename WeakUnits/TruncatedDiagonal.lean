module
public import WeakUnits.MixedTopTransfer

@[expose] public section

/-! # A comparison between the intermediate models with truncated top homs -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}
open Pasting (Arrow Map)

variable {X : Pre (shape (n+1) r)} {Y : Pre (shape n (r+1))}

theorem truncated_forward (h : Truncated (n+1) r X) (k : InjectiveFibrant Y)
    (p : Transform (restrict X) Y) (w : ∀ t, HEquiv (p.val t)) : Truncated n (r+1) Y :=
  let l := forward h.1 k p w
  ⟨l,(step_iff h.1 l p w).mp h.2⟩

theorem extension_test (k : CSS n (r+1) Y) :
    Truncated n (r+1) Y ↔ Truncated (n+1) r (extend Y) := by
  have t := step_iff (right k) k ((diagonal n r).eval Y) (evaluate k.prepared)
  exact ⟨fun h => ⟨right k,t.mpr h.2⟩,fun h => ⟨k,t.mp h.2⟩⟩

theorem truncated_comparison (n r : Nat) :
    Comparison (diagonal n r) (Truncated (n+1) r) (Truncated n (r+1)) where
  right k := (extension_test k.1).mp k
  evaluate k := evaluate k.1.prepared
  represent h := by
    obtain ⟨U,k,f,w⟩ := represent h.1
    exact ⟨U,(extension_test k).mpr ⟨right k,(bounded_iff h.1 (right k) f w).mp h.2⟩,f,w⟩

theorem last_bound {A : Pre (shape 0 r)} : Bounded 0 r A ↔ Multi.TopHoms (n := r) A := by
  induction r with
  | zero => exact Iff.rfl
  | succ r ih => exact forall_congr' fun _ => ih

theorem last_truncated {A : Pre (shape 0 r)} :
    Truncated 0 r A ↔ (Multi.truncated r).member A :=
  (and_congr last last_bound).trans (Multi.truncated_iff _).symm

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
