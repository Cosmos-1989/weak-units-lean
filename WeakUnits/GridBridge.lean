module
public import WeakUnits.GlobalComparison

@[expose] public section

/-! # The explicit rectangle and discretization functors in all dimensions -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
namespace Grid
open Rect.Multi (truncated model)
open Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets tuples_iff)
open Tamsamani.Coordinates (discretize)
open Tamsamani.Coordinates.Completion (realize)
open Tamsamani.Recursive.Essential renaming sets → systems
variable (n : Nat)

theorem fold_global : Global (truncated n).toFold (truncated n).fromFold :=
  ⟨fun {X Y} f => Multi.model_iff X.property.1 Y.property.1 f,
    fun {X Y} f => Multi.extension_iff X.property.1 Y.property.1 f,
    .chain (truncated n).source_chain (.identity _),
    .chain (truncated n).target_chain (.identity _)⟩

theorem tam_global : Global (realize n) (discretize n) :=
  ⟨fun f => Tamsamani.Coordinates.Completion.criterion f,
    fun f => Tamsamani.Coordinates.reflects f,
    .chain (Tamsamani.Coordinates.Completion.discrete_chain n) (.identity _),
    .chain (Tamsamani.Coordinates.Completion.complete_chain n) (.identity _)⟩

def restrictGrid : RelFun (spaces n) (models n) :=
  ((unpack n).follow (truncated n).toFold).follow (writeGrid n)

def extendGrid : RelFun (models n) (spaces n) :=
  ((readGrid n).follow (truncated n).fromFold).follow (pack n)

def completeGrid : RelFun (tupleSets.{0} n) (models n) :=
  ((readSets n).follow (realize n)).follow (writeGrid n)

def components : RelFun (models n) (tupleSets.{0} n) :=
  ((readGrid n).follow (discretize n)).follow (writeSets n)

theorem theta_grid : Global (restrictGrid n) (extendGrid n) :=
  ((unfold_global n).thenPair (fold_global n)).thenPair (grid_global n).swap

theorem proposition_15_1 : Global (completeGrid n) (components n) :=
  ((sets_global n).thenPair (tam_global n)).thenPair (grid_global n).swap

def toSets := (restrictGrid n).follow (components n)
def fromSets := (completeGrid n).follow (extendGrid n)

theorem theta_sets : Global (toSets n) (fromSets n) :=
  (theta_grid n).thenPair (proposition_15_1 n).swap

end Grid
end
end WeakUnits.Theta.Direct
