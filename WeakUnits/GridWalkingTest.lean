module
public import WeakUnits.GridSegalLine

@[expose] public section

/-! # Completeness by the walking isomorphism in the outer simplicial direction -/
namespace WeakUnits.Theta.Positive.Rect.Direct
open Site Strings
open Pasting (Arrow Map HEquiv WeakMap)
open Multi Prolong Prolong.Full Prolong.Full.InnerIndex
noncomputable section
variable {C : Cat} {Y : Pre (delta C)} {n : Nat}
/-- Restriction to the vertex zero of the walking isomorphism on the
outer axis, with every inner index set to zero. -/
def Walk (Y : Pre (delta C)) :=
  Exact (outerSpace Y) Theta.Direct.start (full Theta.Direct.isoNerve)

/-- Repeat the same outer test in each row, retaining the spine
and globularity requirements. -/
def RezkGrid : (n : Nat) → Pre (product n) → Prop :=
  Nat.rec (motive := fun n => Pre (product n) → Prop)
    (fun U => InjectiveFor WeakMap U)
    (fun n test U => InjectiveFor WeakMap U ∧
      (∀ t, HEquiv (U.act (x := (0,t)) (y := (0,(product n).pt))
        (Arrow.ident 0,(product n).last t))) ∧
      Spines U ∧ Walk U ∧ ∀ a, test (row (C := product n) U a))

theorem walk_iff (k : Regular Y) : Walk Y ↔ Complete Y :=
  (Theta.Direct.walking_test (C := theta 0) (outerSpace Y)).trans
    ((Outer.Axes.walking_axis (n := 0) (outer_segal k)).trans (outer_axis Y))

end
end WeakUnits.Theta.Positive.Rect.Direct
