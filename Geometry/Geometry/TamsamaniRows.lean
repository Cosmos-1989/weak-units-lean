module
public import Geometry.SetValuedRows
public import Geometry.PresheafModels
public import WeakUnits.DirectComparison

@[expose] public section

/-! # A relative equivalence with the full subcategory of set-valued diagrams -/

namespace WeakUnits.Geometry.Multi
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
variable {n : ℕ}

open Tamsamani

open Tamsamani.Recursive.Essential (Tuples T tuples_iff DK tupleSets)
open Tamsamani.Recursive (IsSet)
variable {A B D : Rows n} {X Y Z : Space.{0} n}

open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open Tamsamani (DetectsWeak)
open ObjectProperty (homMk)

def admissible (n : ℕ) : ObjectProperty (Rows n) := fun A => Tuples (expand A)

def maps (n : ℕ) : MorphismProperty (Rows n) := fun _ _ f => DK (expandMap f)

def rowModels (n : ℕ) : Relative.{1,0} where
  toCategory := Categories.read (admissible n).FullSubcategory
  weak f := maps n f.hom

theorem constant (h : Tuples X) : IsSet X :=
  Recursive.Essential.isSet ((tuples_iff _).mp h)

theorem admissible_zero (h : Tuples X) : admissible n (atZero X) :=
  (tuples_iff _).mpr ((Recursive.Essential.iso (include_iso (constant h))).mpr
    ((tuples_iff _).mp h))

theorem zero_detects (a : Tuples X) (b : Tuples Y) (f : Hom X Y) :
    maps n (onZero f) ↔ DK f :=
  Recursive.Essential.transport (f := expandMap (onZero f)) f
    (includeZero X) (includeZero Y) (include_iso (constant a)) (include_iso (constant b))
    (fun x => f.nat _ _ x)

def constantDiagram (n : ℕ) : RelFun (rowModels n) (tupleSets.{0} n) where
  obj A := ⟨expand A.obj,A.property⟩
  map f := expandMap f.hom
  one _ := rfl
  mul _ _ := rfl
  weak _ w := w

def takeZero (n : ℕ) : RelFun (tupleSets.{0} n) (rowModels n) where
  obj X := ⟨atZero X.val,admissible_zero X.property⟩
  map f := homMk (onZero f)
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (zero_detects X.property Y.property f).mpr

theorem constant_detects (n : ℕ) : DetectsWeak (constantDiagram n) := fun _ => Iff.rfl
theorem take_detects (n : ℕ) : DetectsWeak (takeZero n) :=
  fun {X Y} => zero_detects X.property Y.property

theorem retract (n : ℕ) :
    (constantDiagram n).follow (takeZero n) = RelFun.identity (rowModels n) := rfl

def sectionMap (n : ℕ) :
    Change ((takeZero n).follow (constantDiagram n)) (.identity (tupleSets.{0} n)) where
  val X := includeZero X.val
  weak X := Recursive.Essential.of_iso (include_iso (constant X.property))
  natural f := (include_natural f).symm

theorem inverse_diagrams (n : ℕ) : DiagramInverses (constantDiagram n) (takeZero n) :=
  ⟨fun _ _ => .refl _,.rev (.step (sectionMap n))⟩

theorem reverse_diagrams (n : ℕ) : DiagramInverses (takeZero n) (constantDiagram n) :=
  ⟨fun _ u => .rev ((Zigzag.step (sectionMap n)).pre u),.refl _⟩

end
end WeakUnits.Geometry.Multi
