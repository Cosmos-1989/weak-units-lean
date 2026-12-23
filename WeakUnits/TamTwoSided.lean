module
public import WeakUnits.TamRealization

@[expose] public section

/-! # Two-sided relative and ordinary localization comparison for Tamsamani diagrams -/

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

open Recursive.Essential (unit_nat unit_iso sets_closed)
open Recursive (homotopyLeg)
open Coreflection (VerticalHomotopy)

def discreteUnit (h : Recursive.Essential.T X) : Hom X (D (view ((resolve n).obj X))) :=
  (Recursive.Essential.unit h).comp (mapD ((resolve n).η X))

theorem discreteUnit_nat (h : Recursive.Essential.T X) (k : Recursive.Essential.T Y)
    (f : Hom X Y) :
    f.comp (discreteUnit k) = (discreteUnit h).comp (mapD (readMap ((resolve n).map f))) := by
  have e := congrArg mapD ((resolve n).natural f)
  rw [mapD_comp,mapD_comp] at e
  exact (congrArg (fun u => u.comp (mapD ((resolve n).η Y))) (unit_nat h k f)).trans
    (congrArg (fun u => (Recursive.Essential.unit h).comp u) e.symm)

theorem discreteUnit_dk (h : Recursive.Essential.T X) :
    Recursive.Essential.DK (discreteUnit h) :=
  comp (of_iso (unit_iso h)) ((detect _).mp (of_discrete h).unit)

def discreteLeg (n : Nat) (K : Edge (sets.{0} n) → Prop) :
    Leg (restrict (.identity _) K) (restrict ((realize n).follow (discretize n)) K) where
  atObj X := discreteUnit X.property
  we X := discreteUnit_dk X.property
  square e _ := discreteUnit_nat _ _ e.arrow

theorem discrete_chain (n) :
    NaturalChain (.identity (sets.{0} n)) ((realize n).follow (discretize n)) :=
  .step (discreteLeg _ _)

theorem complete_chain (n) :
    NaturalChain (.identity (prime n)) ((discretize n).follow (realize n)) :=
  .join (.step (ηLeg _ _)) (.join (.rev (.step (includeLeg _ _))) (.step (projectLeg _ _)))

theorem ordinary (n) : Ordinary.Equivalence (realize n).induced :=
  Ordinary.ordinary_comparison _ _ (fun _ => .step (discreteLeg _ _)) (complete_chain n).global

theorem ordinary_inverse (n) : Ordinary.Equivalence (discretize n).induced :=
  Ordinary.ordinary_comparison _ _
    (fun _ => .join (.step (ηLeg _ _))
      (.join (.rev (.step (includeLeg _ _))) (.step (projectLeg _ _)))) (discrete_chain n).global

theorem bisimplicial (n) :
    Nonempty (VerticalHomotopy (Hom.id _)
      ((nerveMap (realize n)).comp (nerveMap (discretize n)))) ∧
    Nonempty (VerticalHomotopy (Hom.id _) (nerveMap (again n))) ∧
    Nonempty (VerticalHomotopy (nerveMap (viaMiddle n)) (nerveMap (again n))) ∧
    Nonempty (VerticalHomotopy (nerveMap (viaMiddle n))
      ((nerveMap (discretize n)).comp (nerveMap (realize n)))) :=
  ⟨⟨homotopyLeg (sets_closed n) (discreteLeg _ _)⟩,
    ⟨homotopyLeg (closed_diagrams _) (ηLeg _ _)⟩,
    ⟨homotopyLeg (closed_diagrams _) (includeLeg _ _)⟩,
    ⟨homotopyLeg (closed_diagrams _) (projectLeg _ _)⟩⟩

end Completion
end
end WeakUnits.Tamsamani.Coordinates
