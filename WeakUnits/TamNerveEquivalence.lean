module
public import WeakUnits.TamTwoSided
public import WeakUnits.RezkHomotopyEquivalence
public import WeakUnits.FoldedSection

@[expose] public section

/-! # Equivalence on classifying diagrams and their enriched mapping objects -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Site (object_kan)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject Truncated)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V W : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj FibreDK Input Diagram fibre_comp fibre_cancel_right)
open Theta.Positive.Rect.Multi (Fold TopHoms Onto OnHoms recognize truncated truncated_iff)

open Recursive.Essential (layerMap)
open Theta.Positive.Row (fibrantModel fibrantMap replace replace_fibrant replace_equiv)
open Theta.Positive.Rect.Multi

namespace Completion

open Ordinary (RelFun Edge Leg restrict)
open Recursive.Essential (sets models diagram_j diagram_H map_j
  comparison_span detect_T detect of_iso comp fibre_H)
open Rezk (NaturalChain nerveMap)

open Rezk (VerticalEquivalence LevelEquivalence pre post relative_nerve)
open Recursive.Essential (sets_closed cancel_right)

theorem sets_laws (n) : Rezk.WeakLaws (sets.{0} n) where
  compose a b := comp a b
  cancel := by
    intro X Y Z f g e w
    exact cancel_right Y.property Z.property e w

theorem models_laws (n) : Rezk.WeakLaws (prime n) where
  compose h k t := HEquiv.comp (h t) (k t)
  cancel k h t := HEquiv.cancel_right (k t) (h t)

/-- Both homotopy inverses are maps of the entire relative Rezk nerves.
In particular they are defined before taking any completion. -/
theorem nerve_equivalence (n) : VerticalEquivalence (nerveMap (realize n)) :=
  relative_nerve (sets_closed n) (closed_diagrams _) (discrete_chain n) (complete_chain n)

theorem inverse_nerve_equivalence (n) : VerticalEquivalence (nerveMap (discretize n)) :=
  relative_nerve (closed_diagrams _) (sets_closed n) (complete_chain n) (discrete_chain n)

theorem all_degrees (n k) : LevelEquivalence (Rezk.levelMap (nerveMap (realize n)) k) :=
  (nerve_equivalence n).level k

/-- Test with arbitrary bisimplicial targets, including complete Segal spaces.
This statement is simultaneous in the horizontal and vertical indices. -/
theorem all_targets (n) (D : Space 1) :
    VerticalEquivalence (pre (nerveMap (realize n)) D) :=
  (nerve_equivalence n).precompose D

theorem all_parameters (n) (D : Space 1) :
    VerticalEquivalence (post D (nerveMap (realize n))) :=
  (nerve_equivalence n).postcompose D

def toTheta (n) := (realize n).follow (truncated n).fromFold
def fromTheta (n) := (truncated n).toFold.follow (discretize n)

theorem theta_chain (n) :
    NaturalChain (.identity (truncated n).source) ((fromTheta n).follow (toTheta n)) :=
  Rezk.sections (R := realize n) (Q := discretize n)
    (R' := (truncated n).fromFold) (Q' := (truncated n).toFold)
    (complete_chain n) (truncated n).source_chain

theorem sets_chain (n) :
    NaturalChain (.identity (sets.{0} n)) ((toTheta n).follow (fromTheta n)) :=
  Rezk.sections (R := (truncated n).toFold) (Q := (truncated n).fromFold)
    (R' := discretize n) (Q' := realize n)
    (truncated n).target_chain (discrete_chain n)

theorem theta_nerve_equivalence (n) : VerticalEquivalence (nerveMap (toTheta n)) :=
  relative_nerve (sets_closed n) (closed_diagrams _) (sets_chain n) (theta_chain n)

end Completion
end
end WeakUnits.Tamsamani.Coordinates
