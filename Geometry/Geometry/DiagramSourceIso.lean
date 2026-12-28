module
public import Geometry.StrictDiagramSpan
public import Geometry.CylinderPresentationTheorems

@[expose] public section

/-! # The strict diagram comparison on the same source as the completed realization -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Labelled Sides)
open Cells Cells.Native

open Cells.Algebraic (source recDiagram)
open Categories (Base)

variable {Y : J ⥤ Pure}

open Ordinary (Relative RelFun)
open Rewriting.Construction.Tower.Replacement (withHoms)

abbrev cellSource := CellModel.source 4

def asCells : RelFun Algebraic.source cellSource :=
  (Algebraic.toRecursive.follow FourNerve.toTower).follow CellModel.ofGlobular

def fromCells : RelFun cellSource Algebraic.source :=
  (CellModel.toGlobular.follow FourNerve.iso.inverse).follow Algebraic.fromRecursive

theorem from_as : fromCells.follow asCells = RelFun.identity cellSource := by
  change (CellModel.toGlobular.follow
    (FourNerve.iso.inverse.follow FourNerve.toTower)).follow CellModel.ofGlobular = _
  rw [FourNerve.iso.inv_forward]
  exact CellModel.to_of

theorem as_from : asCells.follow fromCells = RelFun.identity Algebraic.source := by
  change ((Algebraic.toRecursive.follow FourNerve.toTower).follow
    (CellModel.ofGlobular.follow CellModel.toGlobular)).follow
      (FourNerve.iso.inverse.follow Algebraic.fromRecursive) = _
  rw [CellModel.of_to]
  change (Algebraic.toRecursive.follow
    (FourNerve.toTower.follow FourNerve.iso.inverse)).follow Algebraic.fromRecursive = _
  rw [FourNerve.iso.forward_inv]
  rfl

abbrev unpack (A : J ⥤ Base cellSource) := A ⋙ Categories.functor fromCells.toFun

theorem post_retract {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
    (k : F.follow G = RelFun.identity C) {A : Fin 2 → J ⥤ Base C}
    (h : WeakSpan (fun j => A j ⋙ Categories.functor F.toFun)) : WeakSpan A := by
  have e : WeakSpan (fun j => A j ⋙ Categories.functor (F.follow G).toFun) := h.post G
  rw [k] at e
  exact e

theorem unpack_span {A : Fin 2 → J ⥤ Base cellSource}
    (h : WeakSpan (fun j => unpack (A j))) : WeakSpan A :=
  post_retract from_as h

end
end WeakUnits.Geometry.Sites.Diagrams
