module
public import Geometry.TamsamaniRows
public import Geometry.ChangeOfIndex
public import Geometry.FoldedDiagrams

@[expose] public section

/-! # Set-valued and space-valued models on the same finite product of simplex categories -/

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

open Rezk.Kan (RelativeIso)

/-- The underlying objects are actual functors (Δⁿ)ᵒᵖ → Type. -/
abbrev tamsamani (n : ℕ) := pulled (rows n) (admissible n) (maps n)

/-- The underlying objects are actual functors (Δⁿ)ᵒᵖ → SSet. -/
abbrev complete (n : ℕ) :=
  pulled (diagrams n) (Sites.iterated n) (Sites.pointwise (product n))

def toRows (n : ℕ) : RelFun (tamsamani n) (rowModels n) :=
  change (rows n) (admissible n) (maps n)

theorem rows_iso (n : ℕ) : RelativeIso (toRows n) := isomorphism _ _ _

def toSites (n : ℕ) : RelFun (complete n) (Sites.foldedModels n) :=
  change (diagrams n) _ _

theorem sites_iso (n : ℕ) : RelativeIso (toSites n) := isomorphism _ _ _

theorem pointwise {X Y : (complete n).Obj} (f : (complete n).Hom X Y) :
    (complete n).weak f ↔ ∀ i, Small.weak (f.hom.app i) := by
  constructor
  · intro w i
    obtain ⟨p,e⟩ := tuple_onto i.unop
    change Small.weak (f.hom.app (op i.unop))
    rw [← e]
    exact w (op p)
  exact fun w i => w (op (tuple n i.unop))

theorem values (X : (complete n).Obj) (i) : SSet.KanComplex (X.obj.obj i) := by
  obtain ⟨p,e⟩ := tuple_onto i.unop
  change SSet.KanComplex (X.obj.obj (op i.unop))
  rw [← e]
  exact Sites.Fibrant.values ((Sites.iterated_description n).fibrant
    ((toSites n).obj X).property) (op p)

def asTuples (n : ℕ) : RelFun (tamsamani n) (tupleSets.{0} n) :=
  (toRows n).follow (constantDiagram n)

def asSets (n : ℕ) : RelFun (tupleSets.{0} n) (tamsamani n) :=
  (takeZero n).follow (rows_iso n).inverse

theorem asTuples_detects (n : ℕ) : DetectsWeak (asTuples n) :=
  comp_detects (detects (rows_iso n)) (constant_detects n)

theorem asSets_detects (n : ℕ) : DetectsWeak (asSets n) :=
  comp_detects (take_detects n) (inverse_detects (rows_iso n))

theorem sets_inverse (n : ℕ) : DiagramInverses (asSets n) (asTuples n) :=
  (reverse_diagrams n).comp (rows_iso n).diagrams

theorem tuples_inverse (n : ℕ) : DiagramInverses (asTuples n) (asSets n) :=
  (forward (rows_iso n)).comp (inverse_diagrams n)

theorem tamsamani_laws (n : ℕ) : Rezk.WeakLaws (tamsamani n) :=
  pull_laws (asTuples_detects n) (tuple_laws n)

theorem tamsamani_ids (n : ℕ) : Rezk.Kan.MG.Ids (tamsamani n) :=
  pull_ids (asTuples_detects n) (tuple_ids n)

theorem complete_laws (n : ℕ) : Rezk.WeakLaws (complete n) :=
  pull_laws (detects (sites_iso n)) (Sites.laws _)

theorem complete_ids (n : ℕ) : Rezk.Kan.MG.Ids (complete n) :=
  pull_ids (detects (sites_iso n)) (Sites.identities _)

end
end WeakUnits.Geometry.Multi
