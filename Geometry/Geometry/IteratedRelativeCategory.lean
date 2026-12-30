module
public import Geometry.IteratedObjectMap
public import Geometry.RecursiveCoordinates

@[expose] public section

/-! # The literal recursion and the category of multisimplicial sets are strictly isomorphic -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open Tamsamani (DetectsWeak)
namespace Level
variable (L : Level n)
def relative : Relative.{1,0} where
  toCategory := Categories.read L.Obj
  weak f := L.weak f

def arrays : RelFun L.relative (rowModels n) where
  obj x := L.view.obj x
  map f := L.view.map f
  one x := L.view.map_id x
  mul f g := L.view.map_comp f g
  weak f w := (L.marks f).mpr w

theorem strict : RelativeIso L.arrays where
  injective := L.view.bijective_obj.injective
  surjective := L.view.bijective_obj.surjective
  faithful {_ _ _ _} h := L.view.map_injective h
  full {_ _} f := L.view.map_surjective f
  reflects f w := (L.marks f).mp w

def asGrid := L.arrays.follow (rows_iso n).inverse
def readGrid := (toRows n).follow L.strict.inverse

theorem decode_encode :
    L.asGrid.follow L.readGrid = RelFun.identity L.relative :=
  (congrArg (fun a => (L.arrays.follow a).follow L.strict.inverse)
    (rows_iso n).inv_forward).trans L.strict.forward_inv

theorem encode_decode :
    L.readGrid.follow L.asGrid = RelFun.identity (tamsamani n) :=
  (congrArg (fun a => ((toRows n).follow a).follow (rows_iso n).inverse)
    L.strict.inv_forward).trans (rows_iso n).forward_inv

theorem grid_inverse : DiagramInverses L.asGrid L.readGrid := by
  unfold DiagramInverses
  rw [L.decode_encode,L.encode_decode]
  exact ⟨fun _ _ => .refl _,.refl _⟩

theorem grid_reverse : DiagramInverses L.readGrid L.asGrid := by
  unfold DiagramInverses
  rw [L.encode_decode,L.decode_encode]
  exact ⟨fun _ _ => .refl _,.refl _⟩

theorem detects_grid : DetectsWeak L.asGrid :=
  comp_detects (Multi.detects L.strict) (inverse_detects (rows_iso n))

theorem detects_read : DetectsWeak L.readGrid :=
  comp_detects (Multi.detects (rows_iso n)) (inverse_detects L.strict)

theorem laws : Rezk.WeakLaws L.relative := pull_laws L.detects_grid (tamsamani_laws n)

theorem identities : Rezk.Kan.MG.Ids L.relative := pull_ids L.detects_grid (tamsamani_ids n)

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
