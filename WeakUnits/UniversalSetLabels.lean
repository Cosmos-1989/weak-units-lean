module
public import WeakUnits.StrictLabelAction
public import WeakUnits.ComparisonOnTuples

@[expose] public section

/-! # Labelling the precise functor of Corollary 15.2 with original source cells -/

namespace WeakUnits.Tamsamani.Named
open Transfer Coordinates
open Recursive (inverse forth)
open Recursive.Essential (Obj Eqv eqv_map)
open Theta (Pre Transform theta)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (designate object_equiv)
open Theta.Direct.Grid.Fibres (Bridge Globes)
open Tamsamani.Fibres (Link Arrow)
open Theta.Positive.Outer (ob)
open Theta.Positive.Rect (rho)
open Cells (StrictMap)
noncomputable section

open Theta.Positive.Outer.Action (hom)
open Recursive.Essential (pair)
open Cells
open Theta.Direct (ThetaAction GlobeLabels Names Reads rooms)

open Theta.Collapse.Wreath (susp)
variable {U V : Four.{0}} {P Q : Pre (theta 4)} {X Y : Space.{0} 4}

open Theta.Direct (UniversalRealization)
open Theta.Direct.Grid (tuples sectionOf)
open Cells.Algebraic (source)
open Recursive.Essential (tupleSets)

def Labelled (F : Ordinary.RelFun source (tupleSets.{0} 4)) :=
  ∃ t : ∀ A : source.Obj, Labelling A.val (F.obj A).val,
    ∀ {A B : source.Obj} (f : source.Hom A B), SetAction (t A) (t B) f.val (F.map f)

theorem to_discrete (F : Ordinary.RelFun source (Theta.Direct.spaces 4))
    (h : Theta.Direct.Labelled F) : Labelled (tuples F) := by
  obtain ⟨l,w⟩ := h
  exact ⟨fun A => all (stage (F.obj A)) (l A),fun {A B} f =>
    transfer (induced (P := F.obj A) (Q := F.obj B) (F.map f)) (w f)⟩

variable (R : UniversalRealization)

def labels (A : source.Obj) : Labelling A.val ((tuples R.functor).obj A).val :=
  all (stage (R.object A)) (R.labels A)

theorem natural {A B : source.Obj} (f : source.Hom A B) :
    SetAction (labels R A) (labels R B) f.val ((tuples R.functor).map f) :=
  transfer (induced (P := R.object A) (Q := R.object B) (R.map f)) (R.labelled_at f)

theorem corollary_15_2 :
    Labelled (tuples R.functor) ∧
    Ordinary.LocalizedInverses (tuples R.functor) (sectionOf Theta.Direct.backward) :=
  ⟨⟨labels R,fun f => natural R f⟩,Theta.Direct.Grid.corollary_15_2 R.presentation⟩

end
end WeakUnits.Tamsamani.Named
