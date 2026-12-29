module
public import WeakUnits.TruncatedDiagonal

@[expose] public section

/-! # A small family of lifting tests for each intermediate truncated model -/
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

open SmallObject Entire
namespace Presentation
variable (R : Theory (CSS n (r+1))) (L : Theory (Truncated (n+1) r))

def topTest : R.Key ⊕ L.Key → Test (shape n (r+1))
  | .inl i => R.test i
  | .inr i => (diagonal n r).pullTest (L.test i)

/-- Take all complete Segal tests together with the pullbacks of the
truncation presentation at the preceding stage. Every test has a
contractible space of solutions against each model. -/
def topStep : Theory (Truncated n (r+1)) where
  Key := R.Key ⊕ L.Key
  test := topTest R L
  fibrant h := h.1.fibrant
  valid := by
    intro T h i
    cases i with
    | inl i => exact R.valid h.1 i
    | inr i => exact (diagonal n r).test_valid _ (L.valid ((extension_test h.1).mp h) i)
  criterion := by
    intro T k e
    have b := R.criterion k (fun i => e (.inl i))
    apply (extension_test b).mpr
    exact L.criterion ((diagonal n r).right_fibrant k)
      (fun i => ((diagonal n r).test_extends (L.test i)).mp (e (.inr i)))

def bounded : ∀ n r, Theory (Truncated n r)
  | n, 0 => Theory.truncated n
  | n, r+1 => topStep (theory n (r+1)) (bounded (n+1) r)
termination_by _ r => r

end Presentation

theorem detects_bounded {X Y : Pre (shape (n+1) r)} (f : Transform X Y) :
    Theory.Local (Truncated (n+1) r) f ↔
      Theory.Local (Truncated n (r+1)) (f.pull (diagonal n r).toFun) :=
  (truncated_comparison _ _).local_iff (Presentation.bounded _ _) f

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
