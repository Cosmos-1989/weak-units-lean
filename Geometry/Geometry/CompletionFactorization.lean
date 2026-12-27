module
public import Geometry.GridFunctors

@[expose] public section

/-! # Factorization through discrete diagrams and functorial completion -/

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

def forgetSets (n : ℕ) : Categories.Base (tamsamani n) ⥤ Sets n where
  obj X := X.val.obj
  map a := a.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetSpaces (n : ℕ) : Categories.Base (complete n) ⥤ Diagrams n where
  obj X := X.val.obj
  map a := a.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetSite (n : ℕ) : Categories.Base (Sites.foldedModels n) ⥤ Sites.Full (product n) where
  obj X := X.val.obj
  map a := a.hom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem factorization (n : ℕ) :
    Categories.functor (R n).toFun ⋙ forgetSpaces n = forgetSets n ⋙ j n ⋙ completion n := by
  apply (diagrams n).comp_functor_injective
  have h : (Categories.functor (R n).toFun ⋙ forgetSpaces n) ⋙ (diagrams n).functor =
      Categories.functor (output n).toFun ⋙ forgetSite n :=
    congrArg (fun a : RelFun (tamsamani n) (Sites.foldedModels n) =>
      Categories.functor a.toFun ⋙ forgetSite n) (R_sites n)
  rw [h,Functor.assoc,Functor.assoc,completed]
  rfl

theorem criterion {X Y : (tamsamani n).Obj} (f : (tamsamani n).Hom X Y) :
    (tamsamani n).weak f ↔ ∀ i, Small.weak (((completion n).map ((j n).map f.hom)).app i) := by
  let P : (Categories.Base (tamsamani n) ⥤ Diagrams n) → Prop := fun L =>
    ∀ i, Small.weak ((L.map (X := ⟨X⟩) (Y := ⟨Y⟩) f).app i)
  have h : P (Categories.functor (R n).toFun ⋙ forgetSpaces n) =
      P (forgetSets n ⋙ j n ⋙ completion n) := congrArg P (factorization n)
  have e := pointwise (n := n) ((R n).map f)
  exact (R_detects n f).symm.trans (e.trans (iff_of_eq h))

def forgetRows (n : ℕ) : Categories.Base (rowModels n) ⥤ Rows n where
  obj X := X.val.obj
  map a := a.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Construct the inverse on all diagrams by taking the components of
the recursive tuple construction and evaluating at simplicial degree zero. -/
def components (n : ℕ) : Diagrams n ⥤ Rows n where
  obj F := atZero (Tamsamani.D (joint F))
  map f := onZero (mapD (jointMap f))
  map_id F := congrArg onZero (mapD_id (joint F))
  map_comp f g := congrArg onZero (mapD_comp (jointMap f) (jointMap g))

theorem D_rows (n : ℕ) : (D n).follow (toRows n) =
    ((((toSites n).follow (Sites.iterated_description n).parse).follow (discretize n)).follow
      (byTuple n)).follow (takeZero n) := by
  let E := ((((toSites n).follow (Sites.iterated_description n).parse).follow
    (discretize n)).follow (byTuple n)).follow (takeZero n)
  exact congrArg (fun a => E.follow a) (rows_iso n).inv_forward

theorem discretization (n : ℕ) :
    (Categories.functor (D n).toFun ⋙ forgetSets n) ⋙ (rows n).functor =
      forgetSpaces n ⋙ components n :=
  congrArg (fun a : RelFun (complete n) (rowModels n) =>
      Categories.functor a.toFun ⋙ forgetRows n) (D_rows n)

end
end WeakUnits.Geometry.Multi
