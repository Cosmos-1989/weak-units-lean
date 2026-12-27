module
public import Geometry.CompletionFactorization
public import Geometry.PresheafResults

@[expose] public section

/-! # Two-sided localization on the categories of actual multisimplicial functors -/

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

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (Comparison compared)
open Cells.Native

scoped instance (n : ℕ) : (Categories.weak (complete n)).IsMultiplicative :=
  Strings.multiplicative (complete_laws n) (complete_ids n)

scoped instance (n : ℕ) : (Categories.weak (tamsamani n)).IsMultiplicative :=
  Strings.multiplicative (tamsamani_laws n) (tamsamani_ids n)

theorem tamsamani_comparison (n : ℕ) : Comparison (asTuples n) (asSets n) :=
  compared (Strings.both ((tuples_inverse n).localize_both (tamsamani_laws n)
    (tuple_laws n) (tamsamani_ids n) (tuple_ids n)))

theorem complete_comparison (n : ℕ) : Comparison (toSites n) (sites_iso n).inverse :=
  compared (Strings.both ((forward (sites_iso n)).localize_both (complete_laws n)
    (Sites.laws _) (complete_ids n) (Sites.identities _)))

def fromTheta (n : ℕ) : RelFun (Sites.thetaModels n) (complete n) :=
  (Sites.fold n).follow (sites_iso n).inverse

def toTheta (n : ℕ) : RelFun (complete n) (Sites.thetaModels n) :=
  (toSites n).follow (Sites.unfoldModel n)

theorem from_to (n : ℕ) : DiagramInverses (fromTheta n) (toTheta n) :=
  (Sites.fold_inverse n).comp (sites_iso n).diagrams

theorem theta_comparison (n : ℕ) : Comparison (fromTheta n) (toTheta n) :=
  compared (Strings.both ((from_to n).localize_both (Sites.laws _) (complete_laws n)
    (Sites.identities _) (complete_ids n)))

abbrev realize (n : ℕ) := (Sites.realize n).follow (fromTheta n)
abbrev choose := (toTheta 4).follow Sites.choose

theorem inverse_globular : DiagramInverses (realize 4) choose :=
  Sites.diagram_inverses.comp (from_to 4)

theorem globular : Comparison (realize 4) choose :=
  compared (Strings.both (inverse_globular.localize_both Globular.source_laws
    (complete_laws 4) (Globular.identities 4) (complete_ids 4)))

theorem proposition_15_1 (n : ℕ) : Comparison (R n) (D n) :=
  compared (Strings.both ((R_inverse n).localize_both (tamsamani_laws n) (complete_laws n)
    (tamsamani_ids n) (complete_ids n)))

theorem corollary_15_2 : Comparison ((realize 4).follow (D 4)) ((R 4).follow choose) :=
  compared (Strings.both ((inverse_globular.comp (D_inverse 4)).localize_both Globular.source_laws
    (tamsamani_laws 4) (Globular.identities 4) (tamsamani_ids 4)))

end
end WeakUnits.Geometry.Multi
