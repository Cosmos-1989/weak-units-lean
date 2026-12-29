module
public import WeakUnits.ChosenStrings
public import WeakUnits.ChainReconstruction

@[expose] public section

/-! # Lifting strings of arbitrary length, including the empty string -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

open MG (Chain)
variable (R : Choice n)

def contraction (A B : Model n) : Pasting.Contraction ((R A).forget (R B)) :=
  Classical.choice (Pasting.TrivialFibration.contracts ((R A).trivial (R B)))

def lift (k : Nat) (x : Chain (source n) m) : Chain (arrows R k) m :=
  Chain.join (A := arrows R k) x.point
    (fun i => (contraction R _ _).sectionMap.app (m := k) (x.edges i))

theorem lift_edge (k : Nat) (x : Chain (source n) m) (i : Fin m) :
    (lift R k x).edges i = (contraction R _ _).sectionMap.app (m := k) (x.edges i) :=
  Chain.adjacent _ _ _

theorem drop_lift (k : Nat) (x : Chain (source n) m) :
    Chain.map (drop R k) (lift R k x) = x := by
  apply Chain.by_edges
  · rfl
  intro i
  exact heq_of_eq ((congrArg (drop R k).map (lift_edge R k x i)).trans
    ((contraction R _ _).right (n := k) (x.edges i)))

theorem lift_natural (s : Delta k l) (x : Chain (source n) m) :
    lift R k x = Chain.map (operator R s) (lift R l x) := by
  apply Chain.by_edges
  · rfl
  intro i
  exact heq_of_eq (((lift_edge R k x i).trans
    ((contraction R _ _).sectionMap.natural (Coordinates.ordinal s) (x.edges i))).trans
      (congrArg (operator R s).map (lift_edge R l x i)).symm)

def sectionMap (m : Nat) :
    Tamsamani.Hom (layer (MG.ordinary (source n)) m) (layer (strings R) m) where
  app {_ k} x := lift R k x
  nat _ s x := lift_natural R s x

theorem split (m : Nat) :
    (sectionMap R m).comp (Rows.level (forgetAll R) m) = Tamsamani.Hom.id _ :=
  Tamsamani.Hom.ext fun x => drop_lift R _ x

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
