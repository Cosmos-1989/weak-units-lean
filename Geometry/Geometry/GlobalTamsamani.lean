module
public import Geometry.GridLocalizations

@[expose] public section

/-! # The unrestricted completion takes discrete Tamsamani objects to truncated models -/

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

open Tamsamani.Coordinates.Completion (Local)
open Theta.Positive.Rect.Direct (Iterated iterated_iff)

open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi.Presentation (folded top)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (Comparison compared)
namespace Global

open Tamsamani.Coordinates.Completion (Admissible of_discrete global_truncated)
variable {S T : (tamsamani n).Obj}

abbrev input (S : (tamsamani n).Obj) := (j n).obj S.obj

theorem admissible_input (S : (tamsamani n).Obj) : Admissible (joint (input S)) :=
  of_discrete ((tuples_iff _).mp S.property)

theorem truncate_input (S : (tamsamani n).Obj) :
    Sites.iterated n ((unrestricted n).replacement.obj (indexed (input S))) :=
  ((Sites.iterated_description n).objects _).mpr (global_truncated (admissible_input S))

theorem truncate_replaced (S : (tamsamani n).Obj) :
    Sites.iterated n ((unrestricted n).replacement.obj ((output n).obj S).obj) := by
  have h : (truncated n).member (Sites.read ((output n).obj S).obj) :=
    ((Sites.iterated_description n).objects _).mp ((output n).obj S).property
  exact ((Sites.iterated_description n).objects _).mpr ((truncated n).forward_closed h
    ((folded n).model _).injective ((folded n).unit _) ((folded n).on_model h.1))

theorem detects_input (f : (tamsamani n).Hom S T) :
    (tamsamani n).weak f ↔ Sites.pointwise (product n)
      ((unrestricted n).replacement.map (indexedMap ((j n).map f.hom))) :=
  (discrete_test f).trans ((unrestricted_test _).symm.trans ((unrestricted n).detect _))

theorem detects_at (f : (tamsamani n).Hom S T) :
    (tamsamani n).weak f ↔ ∀ i, Small.weak
      (((reflect (unrestricted n)).map ((j n).map f.hom)).app i) :=
  (discrete_test f).trans ((unrestricted_test _).symm.trans (detect _ _))

theorem detects_top (f : (tamsamani n).Hom S T) :
    (tamsamani n).weak f ↔ ∀ i, Small.weak
      (((reflect (truncatedGrid n)).map ((j n).map f.hom)).app i) := by
  rw [discrete_test,read_test,← detect]
  exact (Coordinates.Completion.both_tests (admissible_input S) (admissible_input T)
    (presheafMap ((j n).map f.hom))).symm.trans
      ((truncatedGrid n).read_test _).symm

def completedInput (n : ℕ) : RelFun (tamsamani n) (Sites.foldedModels n) where
  obj S := ⟨(unrestricted n).replacement.obj (indexed (input S)),truncate_input S⟩
  map f := homMk ((unrestricted n).replacement.map (indexedMap ((j n).map f.hom)))
  one S := ObjectProperty.hom_ext _ ((unrestricted n).replacement.map_id (indexed (input S)))
  mul f g := ObjectProperty.hom_ext _ ((unrestricted n).replacement.map_comp
    (indexedMap ((j n).map f.hom)) (indexedMap ((j n).map g.hom)))
  weak f := (detects_input f).mp

def twice (n : ℕ) : RelFun (tamsamani n) (Sites.foldedModels n) where
  obj S := ⟨(unrestricted n).replacement.obj ((output n).obj S).obj,truncate_replaced S⟩
  map f := homMk ((unrestricted n).replacement.map ((output n).map f).hom)
  one S := ObjectProperty.hom_ext _ (by
    rw [(output n).one]
    exact (unrestricted n).replacement.map_id _)
  mul f g := ObjectProperty.hom_ext _ (by
    rw [(output n).mul]
    exact (unrestricted n).replacement.map_comp _ _)
  weak {S T} f h := ((unrestricted n).detect _).mp
    (((unrestricted n).on_models _ ((output n).obj S).property.1
      ((output n).obj T).property.1).mpr ((output n).weak f h))

def left (n : ℕ) : Change (completedInput n) (twice n) where
  val S := homMk ((unrestricted n).replacement.map ((intoResolution n).app (input S)))
  weak S := fun i => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv
    (Coordinates.Completion.comparison_left (presheaf (input S)) i.unop))
  natural f := ObjectProperty.hom_ext _ (Sites.read_injective
    (Coordinates.Completion.comparison_square (presheafMap ((j n).map f.hom))).symm)

def right (n : ℕ) : Change (output n) (twice n) where
  val S := homMk ((unrestricted n).unit.app ((output n).obj S).obj)
  weak S := (unrestricted n).unit_weak ((output n).obj S).property.1
  natural f := ObjectProperty.hom_ext _ ((unrestricted n).unit.naturality ((output n).map f).hom)

theorem chain (n : ℕ) : Zigzag (output n) (completedInput n) :=
  .join (.step (right n)) (.rev (.step (left n)))

end Global
end
end WeakUnits.Geometry.Multi
