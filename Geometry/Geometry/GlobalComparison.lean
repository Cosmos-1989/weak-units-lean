module
public import Geometry.GlobalTamsamani

@[expose] public section

/-! # Tamsamani comparison for the unrestricted completion on all input diagrams -/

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

def forward (n : ℕ) : RelFun (tamsamani n) (complete n) :=
  (completedInput n).follow (sites_iso n).inverse

theorem change_index (n : ℕ) : (forward n).follow (toSites n) = completedInput n :=
  congrArg (fun a => (completedInput n).follow a) (sites_iso n).inv_forward

theorem factorization (n : ℕ) :
    Categories.functor (forward n).toFun ⋙ forgetSpaces n =
      forgetSets n ⋙ j n ⋙ reflect (unrestricted n) := by
  apply (diagrams n).comp_functor_injective
  have h : (Categories.functor (forward n).toFun ⋙ forgetSpaces n) ⋙ (diagrams n).functor =
      Categories.functor (completedInput n).toFun ⋙ forgetSite n :=
    congrArg (fun a : RelFun (tamsamani n) (Sites.foldedModels n) =>
      Categories.functor a.toFun ⋙ forgetSite n) (change_index n)
  rw [h,Functor.assoc,Functor.assoc,commutes]
  rfl

theorem detects (n : ℕ) : DetectsWeak (forward n) :=
  comp_detects (U := completedInput n) (fun f => (detects_input f).symm)
    (inverse_detects (sites_iso n))

theorem zigzag (n : ℕ) : Zigzag (R n) (forward n) :=
  (chain n).post (sites_iso n).inverse

theorem inverse (n : ℕ) : DiagramInverses (forward n) (D n) :=
  ⟨fun I u => .join ((R_inverse n).1 I u) (((zigzag n).post (D n)).pre u),
    .join (R_inverse n).2 ((zigzag n).pre (D n))⟩

theorem reverse (n : ℕ) : DiagramInverses (D n) (forward n) :=
  ⟨fun I u => .join ((D_inverse n).1 I u) (((zigzag n).pre (D n)).pre u),
    .join (D_inverse n).2 ((zigzag n).post (D n))⟩

theorem proposition_15_1 (n : ℕ) : Comparison (forward n) (D n) :=
  compared (Strings.both ((inverse n).localize_both (tamsamani_laws n) (complete_laws n)
    (tamsamani_ids n) (complete_ids n)))

open Cells.Native
theorem corollary_15_2 : Comparison ((realize 4).follow (D 4)) ((forward 4).follow choose) :=
  compared (Strings.both ((inverse_globular.comp (reverse 4)).localize_both Globular.source_laws
    (tamsamani_laws 4) (Globular.identities 4) (tamsamani_ids 4)))

open scoped Sites.Presented

theorem ambient_comparison (n : ℕ) :
    Comparison (truncatedGrid n).toModels (truncatedGrid n).forget :=
  (truncatedGrid n).comparison

theorem full_comparison (n : ℕ) :
    Comparison (unrestricted n).toModels (unrestricted n).forget :=
  (unrestricted n).comparison

theorem via_truncation (n : ℕ) :
    Comparison ((completedInput n).follow (truncatedGrid n).forget)
      (((truncatedGrid n).toModels.follow (sites_iso n).inverse).follow (D n)) := by
  rw [← show (forward n).follow (toSites n) = completedInput n from change_index n]
  exact compared (Strings.both ((((inverse n).comp (Multi.forward (sites_iso n))).comp
    (truncatedGrid n).backward).localize_both (tamsamani_laws n)
      (truncatedGrid n).weak_laws (tamsamani_ids n) (truncatedGrid n).ids))

end Global
end
end WeakUnits.Geometry.Multi
