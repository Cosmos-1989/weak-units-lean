module
public import WeakUnits.TamCompletionMaps
public import WeakUnits.ChainComposition

@[expose] public section

/-! # Completion as a relative functor on the recursive Tamsamani category -/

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

def realize (n) : RelFun (sets.{0} n) (truncated n).target where
  obj X := ⟨(resolve n).obj X.val,(of_discrete X.property).member⟩
  map f := (resolve n).map f
  one _ := (resolve n).one _
  mul _ _ := (resolve n).mul _ _
  weak {X Y} f h := preserves (of_discrete X.property) (of_discrete Y.property) f
    ((map_j X.property Y.property f).mp h)

theorem criterion {P Q : (sets.{0} n).Obj} (f : (sets n).Hom P Q) :
    (truncated n).target.weak ((realize n).map f) ↔ (sets n).weak f :=
  ⟨fun h => (map_j P.property Q.property f).mpr
    (reflects (of_discrete P.property) (of_discrete Q.property)
      (diagram_j Q.property).1 f h),(realize n).weak f⟩

abbrev prime (n) := (truncated n).target

theorem good (P : (prime n).Obj) : Admissible (view P.val) :=
  of_complete P.property.1 ((truncated_iff _).mp P.property).2

theorem input (P : (prime n).Obj) : Diagram (view P.val) := ((compare n).obj P).property

def again (n) : RelFun (prime n) (prime n) where
  obj P := ⟨(resolve n).obj (view P.val),(good P).member⟩
  map q := (resolve n).map (readMap q)
  one _ := (resolve n).one _
  mul q r := (resolve n).mul (readMap q) (readMap r)
  weak {P Q} q h := preserves (good P) (good Q) _ ((compare n).weak q h)

def viaMiddle (n) : RelFun (prime n) (prime n) where
  obj P := ⟨(resolve n).obj (H (view P.val)),(of_middle (input P)).member⟩
  map q := (resolve n).map (mapH (readMap q))
  one _ := (resolve n).one _
  mul q r := (resolve n).mul (mapH (readMap q)) (mapH (readMap r))
  weak {P Q} q h := preserves (of_middle (input P)) (of_middle (input Q)) _
    (fibre_H ((compare n).weak q h))

def ηLeg (n : Nat) (K : Edge (prime n) → Prop) :
    Leg (restrict (.identity _) K) (restrict (again n) K) where
  atObj P := into P.val
  we P := into_equiv P.property.1
  square e _ := into_natural e.arrow

def includeLeg (n : Nat) (K : Edge (prime n) → Prop) :
    Leg (restrict (viaMiddle n) K) (restrict (again n) K) where
  atObj P := (resolve n).map (inclusion (view P.val))
  we P := preserves (of_middle (input P)) (good P) _
    (comparison_span (input P)).2.2.1
  square e _ :=
    ((resolve n).mul _ _).symm.trans
      ((congrArg (resolve n).map (inclusion_natural (readMap e.arrow))).trans
        ((resolve n).mul _ _))

def projectLeg (n : Nat) (K : Edge (prime n) → Prop) :
    Leg (restrict (viaMiddle n) K) (restrict ((discretize n).follow (realize n)) K) where
  atObj P := (resolve n).map (left (view P.val))
  we P := preserves (of_middle (input P)) (of_discrete (tamsamani P.property.1)) _
    (comparison_span (input P)).2.2.2.1
  square e _ :=
    ((resolve n).mul _ _).symm.trans
      ((congrArg (resolve n).map (left_natural (readMap e.arrow))).trans
        ((resolve n).mul _ _))

end Completion
end
end WeakUnits.Tamsamani.Coordinates
