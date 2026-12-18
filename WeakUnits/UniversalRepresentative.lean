module
public import WeakUnits.UniversalSets
public import WeakUnits.LastHom

@[expose] public section

/-! # The innermost universal comparison and the exact mapping test for the outer adjoint -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Outer.Action
open Pasting (SimpIso HEquiv)
variable (a : U.D.Frame)

open Realization

theorem last_presents (W : Marking (Theta.Disks.globes 0) (U.lastSource a)) :
    Presents W (U.lastMap a) (empty_test W _ _) :=
  zero (U.last_weak a) W

theorem last_target (c : Outer.Rezk X) : Outer.CompleteSegal (U.lastTarget a) :=
  (U.complete_homs c).2.2.2 _ a.src a.tgt

def Universal (c : Outer.Rezk X) : Prop := Presents U.marks U.labelling (U.marked c)

theorem exact_test (c : Outer.Rezk X) : Local (U.adjoint c) ↔ U.Universal c :=
  adjoint_iff U.marks U.labelling (U.marked c) (U.triangle c)

theorem test_on_rectangles (c : Outer.Rezk X) : Local (U.adjoint c) ↔
    ∀ T : Pre (theta 4), Outer.CompleteSegal T →
      HEquiv ((test U.marks U.labelling (U.marked c) T).thenMap
        (Theta.Disks.comparison U.marks T)) :=
  (U.exact_test c).trans (rectangles_iff _ _ _)

theorem test_on_pure (c : Outer.Rezk X) : Local (U.adjoint c) ↔
    ∀ T : Pre (theta 4), Outer.CompleteSegal T →
      HEquiv ((test U.marks U.labelling (U.marked c) T).thenMap
        ((PureSite.includeStrict U.marks T).thenMap (PureSite.down U.marks T))) :=
  (U.exact_test c).trans (pure_iff _ _ _)
end
end Representative
end WeakUnits.Rewriting.Construction
