module
public import Geometry.GridUniversal

@[expose] public section

/-! # Detection by complete targets and its restriction to set-valued diagrams -/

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

theorem on_models (a : F ⟶ G) (h : Folded F) (k : Folded G) :
    tested n a ↔ ∀ i, Small.weak (a.app i) := by
  have t : tested n a ↔ Sites.pointwise (product n) ((diagrams n).functor.map a) :=
    (read_test a).trans ((Coordinates.Completion.between ((folded_iff _).mp h)
      ((folded_iff _).mp k) _).trans (Sites.pointwise_fibrant _ ((Sites.fibrant_iff _).mpr
      ((folded_iff _).mp h).injective) ((Sites.fibrant_iff _).mpr ((folded_iff _).mp k).injective)).symm)
  rw [t]
  constructor
  · intro w i
    obtain ⟨p,e⟩ := tuple_onto i.unop
    change Small.weak (a.app (op i.unop))
    rw [← e]
    exact w (op p)
  exact fun w i => w (op (tuple n i.unop))

theorem unit_tested (F : Diagrams n) : tested n ((unit n).app F) :=
  (tested_iff _).mpr fun _ k => Small.equivalence.mpr
    (Pasting.HEquiv.of_trivial ((Small.trivial_iff _).mp (universal F k)))

theorem test_completion (a : F ⟶ G) : tested n a ↔ tested n ((completion n).map a) := by
  rw [read_test,read_test]
  let P : (Diagrams n ⥤ Sites.Full (product n)) → Prop := fun R => Local (Sites.readMap (R.map a))
  have e : P (completion n ⋙ (diagrams n).functor) = P (resolved n) := congrArg P (completed n)
  exact (Coordinates.Completion.local_iff (presheafMap a)).trans (iff_of_eq e.symm)

theorem completion_detects (a : F ⟶ G) (h : Folded ((completion n).obj F))
    (k : Folded ((completion n).obj G)) :
    tested n a ↔ ∀ i, Small.weak (((completion n).map a).app i) :=
  (test_completion _).trans (on_models _ h k)

theorem discrete_output (X : (tamsamani n).Obj) :
    Sites.iterated n ((diagrams n).functor.obj ((completion n).obj ((j n).obj X.obj))) := by
  let P : (Categories.Base (tamsamani n) ⥤ Diagrams n) → Prop := fun R =>
    Sites.iterated n ((diagrams n).functor.obj (R.obj ⟨X⟩))
  have h : P (Categories.functor (R n).toFun ⋙ forgetSpaces n) :=
    ((toSites n).obj ((R n).obj X)).property
  rw [factorization] at h
  exact h

theorem discrete_folded (X : (tamsamani n).Obj) :
    Folded ((completion n).obj ((j n).obj X.obj)) := (discrete_output X).1

theorem discrete_universal (X : (tamsamani n).Obj) (k : Folded H) :
    Small.Trivial (pre ((unit n).app ((j n).obj X.obj)) H) :=
  universal _ k

end
end WeakUnits.Geometry.Multi
