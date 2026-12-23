module
public import WeakUnits.TamObjectUnit
public import WeakUnits.FoldedSummands
public import WeakUnits.TamSumComponents

@[expose] public section

/-! # The sum of strict fibres is the pullback along the named object tuples -/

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

open Theta.Positive.Assembly (fullSum)
open Theta.Positive.Assembly.Sums (casesMap)
open Theta.Positive.Rect.Tuple (coords coordinates_kan forget)
variable (f : Hom A (view S))

abbrev named (a : Tuple A m) : Pts S m := names S (fun i => f.app (a i))

abbrev piece (a : Tuple A m) := EF S (named f a)

abbrev pieces (m) := fullSum (fun a : Tuple A m => piece f a)

def project (m) : Transform (pieces f m) (lane S m) :=
  casesMap (fun a => forget S (named f a))

abbrev tupleLabel (m : Nat) (t : (grid n).Obj) :=
  Pasting.Families.map (fun _ : Fin (m+1) => (label f).val t)

def forkIso (m : Nat) (t : (grid n).Obj) :
    SimpIso ((pieces f m).obj t) (Pasting.Fork.obj (coords S m t) (tupleLabel f m t)) where
  to := ⟨fun z => ⟨z.2.val,z.1,z.2.property⟩,fun _ _ => rfl⟩
  inv := ⟨fun z => ⟨z.snd,⟨z.fst,z.meet⟩⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

theorem project_equiv (k : InjectiveFibrant S) (e : ∀ t, HEquiv ((label f).val t)) (m) (t) :
    HEquiv ((project f m).val t) := by
  have a : HEquiv (tupleLabel f m t) := Pasting.Families.equiv
    (f := fun _ : Fin (m+1) => (label f).val t) (fun _ => e t)
      (fun _ => Pasting.discrete_kan _) (fun _ => object_kan k _)
  have b : Pasting.KanFibration (coords S m t) := coordinates_kan k m t
  have w : HEquiv (Pasting.Fork.first (coords S m t) (tupleLabel f m t)) :=
    Pasting.MappingPath.by_fibres (Pasting.Fork.last (coords S m t) (tupleLabel f m t)) (coords S m t)
      (f := Pasting.Fork.first _ _) (g := tupleLabel f m t) (fun z => z.meet)
      (Pasting.MappingPath.right_kan b) b (Pasting.Families.kan (fun _ => Pasting.discrete_kan _))
      (Pasting.Families.kan (fun _ => object_kan k _)) a Pasting.MappingPath.first_equiv
  exact (HEquiv.of_iso (forkIso f m t)).comp w

theorem piece_injective (k : InjectiveFibrant S) (a : Tuple A m) :
    InjectiveFibrant (piece f a) := Theta.Positive.Rect.Tuple.injective k _

theorem pieces_injective (k : InjectiveFibrant S) (m) : InjectiveFibrant (pieces f m) :=
  sum_injective (piece_injective f k)

end Completion
end
end WeakUnits.Tamsamani.Coordinates
