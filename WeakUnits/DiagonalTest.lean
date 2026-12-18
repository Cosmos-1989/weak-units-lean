module
public import WeakUnits.DiagonalKan
public import WeakUnits.FunctionFibrations

@[expose] public section

/-! # A diagonal lifting test stated entirely via simplicial function complexes -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

def Tests (Z : Simp) := ∀ n i, 0 < n → i ≤ n → ∀ a : PartialMap (Horn.horn n i) Z,
  ∃ b : PartialMap (Pasting.full (simplex n)) Z, b.restr (Horn.includeHorn n i) = a

def Vertical (f : Transform X Y) :=
  ∀ {U V : Pre delta} (i : Transform U V), SmallObject.Mono i →
    (∀ x Z, Tests Z → TrivialFibration (Functions.pre (i.val x) Z)) → SmallObject.Lifts i f

theorem checked_diagonal {f : Transform X Y} (k : Vertical f)
    {S : Pasting.Sub (simplex n)} {j : Pasting.Below S (Pasting.full _)}
    (h : Pasting.Lifts (rowMap f n) j) : Pasting.Lifts (diagMap f) j :=
  diagonal_lift (fun i a b => k i a (fun x Z l => Functions.trivial
    ((Horn.object_test Z).mpr l) (a x) (b x))) h

end Bisimplex
end WeakUnits.Theta
