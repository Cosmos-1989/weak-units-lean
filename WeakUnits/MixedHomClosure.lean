module
public import WeakUnits.TupleSiteEquivalence
public import WeakUnits.FoldedTruncation

@[expose] public section

/-! # Closure of the intermediate complete objects under fixing a pair of objects -/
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

theorem CSS.homs {Y : Pre (shape n (r+1))} (h : CSS n (r+1) Y)
    (z : Tuple.Points (C := shape n r) Y 1) : CSS n r (Tuple.fibre Y z) := by
  induction r generalizing n with
  | zero =>
    have k : CompleteSegal (n := n+1) (extend Y) := right h
    obtain ⟨a,b,f,w⟩ := Tuple.all_pairs (Ran.identical (Wide.all (theta n)))
      (X := extend Y) (T := Y) ((diagonal n 0).eval Y)
      k.fibrant.injective h.fibrant (evaluate h.prepared) z
    exact CSS.transfer (n := n) (r := 0) (k.hom a b) (Tuple.injective h.fibrant z) f w
  | succ r ih =>
    let F := diagonal n r
    have k := right h
    obtain ⟨b,f,w⟩ := Tuples.all_fibres F (X := extend Y)
      ((diagonal n (r+1)).eval Y) k.1 h.fibrant (evaluate h.prepared) z
    exact forward (ih k b) (Tuple.injective h.fibrant z) f w

def Bounded (n : Nat) : ∀ r, Pre (shape n r) → Prop
  | 0, X => Multi.Top (n := n) X
  | r+1, X => ∀ z : Tuple.Points (C := shape n r) X 1, Bounded n r (Tuple.fibre X z)

def Truncated (n r : Nat) (X : Pre (shape n r)) := CSS n r X ∧ Bounded n r X

theorem Truncated.homs {Y : Pre (shape n (r+1))} (h : Truncated n (r+1) Y)
    (z : Tuple.Points (C := shape n r) Y 1) : Truncated n r (Tuple.fibre Y z) :=
  ⟨h.1.homs z,h.2 z⟩

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
