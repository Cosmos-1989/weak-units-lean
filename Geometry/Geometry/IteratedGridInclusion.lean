module
public import Geometry.IteratedRelativeCategory
public import Geometry.RecursiveGridImage

@[expose] public section

/-! # Flattening the simplicial object is exactly the multisimplicial inclusion before completion -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open Tamsamani (DetectsWeak)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
namespace Level
variable (L : Level n)
def unpack : Categories.Base L.relative ⥤ L.Obj where
  obj X := X.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def arraysUnderlying : L.Obj ⥤ Rows n := L.view ⋙ (admissible n).ι

theorem next_rows :
    L.successor.arraysUnderlying = L.condition.ι ⋙ post L.arraysUnderlying ⋙ flatten n := rfl

def underlyingRows (n : ℕ) : Categories.Base (rowModels n) ⥤ Rows n where
  obj X := X.val.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def inclusion := Categories.functor L.asGrid.toFun ⋙ forgetSets n

theorem read_rows :
    L.inclusion ⋙ (rows n).functor = L.unpack ⋙ L.arraysUnderlying :=
  congrArg (fun a => Categories.functor (L.arrays.follow a).toFun ⋙ underlyingRows n)
    (rows_iso n).inv_forward

theorem computed :
    L.inclusion = L.unpack ⋙ L.arraysUnderlying ⋙ (rows n).inverse := by
  apply (rows n).comp_functor_injective
  rw [L.read_rows,Functor.assoc,Functor.assoc,(rows n).counit_eq]
  rfl

def realize := L.asGrid.follow (Global.forward n)
def components := (Multi.D n).follow L.readGrid

theorem factorization :
    Categories.functor L.realize.toFun ⋙ forgetSpaces n =
      L.inclusion ⋙ Multi.j n ⋙ Global.reflect (Global.unrestricted n) :=
  congrArg (fun a => Categories.functor L.asGrid.toFun ⋙ a) (Global.factorization n)

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
