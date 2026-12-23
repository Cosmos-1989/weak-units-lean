module
public import WeakUnits.TamSegalSquare

@[expose] public section

/-! # The functor from complete n-fold Segal spaces to Tamsamani objects -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj Cell Eqv Step Related pair face eqv_map)
open Theta.Positive.Rect.Tuple (walk connected)
open Theta.Positive.Rect.Multi (Fold TopHoms)

open Recursive.Essential (FibreDK Input Diagram detect_T comparison_span)
open Theta.Positive.Rect.Multi (truncated truncated_iff)
open Ordinary (RelFun)

theorem Chart.input (c : Chart X U) (k : Fold n U) : Input X := by
  induction n with
  | zero => trivial
  | succ n ih => exact fun _ a => ⟨c.segal_dk k a,ih (c.cut a) (k.onTuple _)⟩

theorem Chart.diagram (c : Chart X U) (k : Fold n U) (t : TopHoms U) : Diagram X :=
  ⟨c.input k,c.fibreCondition k t⟩

theorem tamsamani (k : Fold n U) : Recursive.Essential.T (D (view U)) :=
  (detect_T _).mp ((standard U).input k)

/-- Forget completeness while preserving all strict tuple fibres. -/
def compare (n : Nat) : RelFun (truncated n).target (Recursive.Essential.models.{0} n) where
  obj X := ⟨view X.val,(standard X.val).diagram
    ((truncated_iff _).mp X.property).1 ((truncated_iff _).mp X.property).2⟩
  map f := readMap f
  one _ := rfl
  mul _ _ := rfl
  weak := by
    intro X Y f w
    exact map_dk _ ((truncated_iff _).mp X.property).1.injective
      ((truncated_iff _).mp Y.property).1.injective w

def discretize (n : Nat) : RelFun (truncated n).target (Recursive.Essential.sets.{0} n) :=
  (compare n).follow (Recursive.Essential.components n)

theorem complete_span (k : Fold n U) (t : TopHoms U) :
    Diagram (H (view U)) ∧ Recursive.Essential.T (D (view U)) ∧
    FibreDK (inclusion (view U)) ∧ FibreDK (left (view U)) ∧
    ∀ p, Fills (H (view U)) p :=
  comparison_span ((standard U).diagram k t)

end
end WeakUnits.Tamsamani.Coordinates
