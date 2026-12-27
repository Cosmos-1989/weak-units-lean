module
public import Geometry.GridCompletion

@[expose] public section

/-! # Explicit completion and discretization on the full subcategories -/

namespace WeakUnits.Geometry.Multi
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
variable {n : ℕ}

open Tamsamani

open Tamsamani.Recursive.Essential (Tuples T tuples_iff DK tupleSets)
open Tamsamani.Recursive (IsSet)
variable {A B : Rows n} {X Y Z : Space.{0} n}

open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open Tamsamani (DetectsWeak)
open ObjectProperty (homMk)

open Rezk.Kan (RelativeIso)

open Tamsamani.Coordinates (view)
open Tamsamani.Coordinates.Completion (resolve into)
open Theta.Positive.Rect.Multi (truncated Fold)
variable {F G H : Diagrams n}

open Tamsamani.Recursive.Essential (sets)
open Tamsamani.Coordinates (discretize)

def total (n : ℕ) : RelFun (tupleSets.{0} n) (sets.{0} n) where
  obj X := ⟨X.val,(tuples_iff _).mp X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

def byTuple (n : ℕ) : RelFun (sets.{0} n) (tupleSets.{0} n) where
  obj X := ⟨X.val,(tuples_iff _).mpr X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

def send (n : ℕ) : RelFun (tamsamani n) (sets.{0} n) := (asTuples n).follow (total n)

def back (n : ℕ) : RelFun (sets.{0} n) (tamsamani n) := (byTuple n).follow (asSets n)

def output (n : ℕ) : RelFun (tamsamani n) (Sites.foldedModels n) :=
  ((send n).follow (Coordinates.Completion.realize n)).follow (Sites.iterated_description n).write

def R (n : ℕ) : RelFun (tamsamani n) (complete n) :=
  (output n).follow (sites_iso n).inverse

def D (n : ℕ) : RelFun (complete n) (tamsamani n) :=
  (((toSites n).follow (Sites.iterated_description n).parse).follow (discretize n)).follow (back n)

theorem R_sites (n : ℕ) : (R n).follow (toSites n) = output n :=
  congrArg (fun a => (output n).follow a) (sites_iso n).inv_forward

theorem R_detects (n : ℕ) : DetectsWeak (R n) :=
  comp_detects (U := output n)
    (comp_detects (U := (send n).follow (Coordinates.Completion.realize n))
      (comp_detects (U := send n) (asTuples_detects n)
        (fun f => Coordinates.Completion.criterion f))
      (detects (Sites.iterated_description n).relative_iso))
    (inverse_detects (sites_iso n))

theorem D_detects (n : ℕ) : DetectsWeak (D n) :=
  comp_detects (V := back n)
    (comp_detects (V := discretize n)
      (comp_detects (detects (sites_iso n)) (Sites.iterated_description n).detects)
      (fun f => Coordinates.reflects f))
    (comp_detects (U := byTuple n) (fun _ => Iff.rfl) (asSets_detects n))

theorem R_inverse (n : ℕ) : DiagramInverses (R n) (D n) := by
  have a : DiagramInverses (send n) (back n) :=
    (tuples_inverse n).comp (U := total n) (V := byTuple n) ⟨fun _ _ => .refl _,.refl _⟩
  have b : DiagramInverses (Coordinates.Completion.realize n) (discretize n) :=
    ⟨fun _ u => .chain (Coordinates.Completion.discrete_chain n) u,
      .chain (Coordinates.Completion.complete_chain n) (.identity _)⟩
  exact ((a.comp b).comp (Sites.iterated_description n).diagrams_inverse).comp (sites_iso n).diagrams

theorem D_inverse (n : ℕ) : DiagramInverses (D n) (R n) := by
  have a : DiagramInverses (back n) (send n) :=
    Ordinary.DiagramInverses.comp (F := byTuple n) (G := total n)
      ⟨fun _ _ => .refl _,.refl _⟩ (sets_inverse n)
  have b : DiagramInverses (discretize n) (Coordinates.Completion.realize n) :=
    ⟨fun _ u => .chain (Coordinates.Completion.complete_chain n) u,
      .chain (Coordinates.Completion.discrete_chain n) (.identity _)⟩
  exact (((forward (sites_iso n)).comp (Sites.iterated_description n).reverse).comp b).comp a

end
end WeakUnits.Geometry.Multi
