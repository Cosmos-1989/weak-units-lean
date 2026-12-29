module
public import Geometry.AllGridDiagrams

@[expose] public section

/-! # Global comparisons between the entire model and its fibrant objects -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta.Positive.Rect (product)
open Sites (Presented)
noncomputable section
variable {n : ℕ} {F G H : Diagrams n} (P : Presented (product n))
namespace Models
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open ObjectProperty (homMk)

def intoReplacement (n : ℕ) : Change (.identity (Target n))
    ((replace n).follow (includeFibrant n)) where
  val := (embed (truncatedGrid n)).app
  weak := test_unit (truncatedGrid n)
  natural f := (embed (truncatedGrid n)).naturality f

def betweenModels (n : ℕ) : Change (.identity (Multi.complete n))
    ((includeFibrant n).follow (replace n)) where
  val X := homMk ((embed (truncatedGrid n)).app X.obj)
  weak X := (evaluated _).mpr (on_model (truncatedGrid n) X.property)
  natural f := ObjectProperty.hom_ext _ ((embed (truncatedGrid n)).naturality f.hom)

theorem inverse (n : ℕ) : DiagramInverses (includeFibrant n) (replace n) :=
  ⟨fun _ u => (Zigzag.step (betweenModels n)).pre u,.step (intoReplacement n)⟩

theorem laws (n : ℕ) : Rezk.WeakLaws (Target n) :=
  pull_laws (detects_replace n) (complete_laws n)

theorem ids (n : ℕ) : Rezk.Kan.MG.Ids (Target n) :=
  pull_ids (detects_replace n) (complete_ids n)

def discrete (n : ℕ) : RelFun (tamsamani n) (Target n) where
  obj S := (j n).obj S.obj
  map f := (j n).map f.hom
  one _ := (j n).map_id _
  mul _ _ := (j n).map_comp _ _
  weak f h := (detect (truncatedGrid n) _).mpr ((detects_top f).mp h)

theorem detects_discrete (n : ℕ) : Tamsamani.DetectsWeak (discrete n) :=
  fun f => (detect (truncatedGrid n) ((j n).map f.hom)).trans (detects_top f).symm

abbrev back (n : ℕ) := (replace n).follow (D n)
abbrev completed (n : ℕ) := (R n).follow (includeFibrant n)

theorem completed_inverses (n : ℕ) : DiagramInverses (completed n) (back n) :=
  (R_inverse n).comp (inverse n)

end Models
end
end WeakUnits.Geometry.Multi.Global
