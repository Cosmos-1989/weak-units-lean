module
public import WeakUnits.TamCompletionStable

@[expose] public section

/-! # The recursive test is inherited by each layer of a globular input -/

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

open Recursive (inverse forth back iso_discrete iso_inclusion globular_fills)
open Recursive.Essential (iso detect_T criterion)
open Theta.Positive.Rect.Prolong (row_injective)

theorem globular_layer (g : Globular A) (m) : Globular (layer A m) :=
  (zero_layers _).mp (((zero_layers _).mpr g).2 m)

theorem discrete_test (g : Globular X) :
    Input X ↔ Recursive.Essential.T (discrete X) :=
  (detect_T X).trans (iso (iso_discrete (iso_inclusion g)))

theorem layer_test (g : Globular A) (h : Input A) (m) : Input (layer A m) :=
  (discrete_test (globular_layer g m)).mpr
    (((criterion _).mp ((discrete_test g).mp h)).2.1 m)

def axisIso {f : Hom X Y} (h : Iso f) (p : Shape n) : SimpIso (axis X p) (axis Y p) :=
  ⟨onAxis f p,onAxis (inverse h) p,forth h,back h⟩

theorem trunc_of_globular (g : Globular X) (h : FibreCondition X) (p : Shape n) :
    Truncated (axis X p) :=
  (axisIso (iso_inclusion g) p).symm.truncated (truncated_axis (left_lifting X h p))

theorem layer_diagram (g : Globular A) (h : Diagram A) (m) : Diagram (layer A m) :=
  ⟨layer_test g h.1 m,globular_fills (globular_layer g m)
    (fun p => fills (trunc_of_globular g h.2 (cons m p)))⟩

theorem lane_injective (h : InjectiveFibrant S) (m) : InjectiveFibrant (lane S m) :=
  row_injective ((Theta.Positive.Rect.Prolong.Full.forms (grid n)).restrict_fibrant h) m

def insert (R : Completion n) (A : Space.{0} (n+1)) (m : Nat) :
    Transform (R.obj (layer A m)) (lane (R.levels A) m) where
  val _ := Pasting.identity _
  natural := by
    intro x y k a z
    change ((R.obj (layer A m)).act a).app z = ((R.obj (layer A m)).act a).app
      (((R.map (operator A (Arrow.ident m))).val y).app z)
    erw [operator_one,R.one]
    rfl

theorem level_comparison {R : Completion n} (e : Comparison R)
    (g : Globular A) (h : Diagram A) (m) :
    Fold n (lane (R.rows A) m) ∧ TopHoms (lane (R.rows A) m) ∧
      FibreDK (layerMap (R.toRows A) m) := by
  obtain ⟨k,t,w⟩ := e (globular_layer g m) (layer_diagram g h m)
  have l : InjectiveFibrant (lane (R.rows A) m) := lane_injective (R.rows_injective A) m
  let q : Transform (R.obj (layer A m)) (lane (R.rows A) m) :=
    (R.insert A m).thenMap (laneMap (replace (R.levels A)) m)
  have v (x) : HEquiv (q.val x) := replace_equiv (R.levels A) (m,x)
  refine ⟨push_fold k l q v,(push_top k l q v).mp t,?_⟩
  exact fibre_comp w (map_dk q k.injective l v)

end Completion
end
end WeakUnits.Tamsamani.Coordinates
