module
public import WeakUnits.MatchedHoms

@[expose] public section

/-! # Top cells and components over an arbitrary fixed boundary -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

open Recursive (inverse forth back iso_inverse)
variable {W : Pre (grid 0)} {Z : Space.{0} 0} (l : Link W Z)

def Link.cell (x : (W.obj ()).obj 0) : Obj Z :=
  l.name.app (dobj l.row ((l.chart.simp ()).inv.app x))

def Link.component (x : Obj Z) : (W.obj ()).components :=
  (l.chart.simp ()).to.components
    (pcMap (inclusion l.row) () ((inverse l.iso).app x))

theorem Link.component_bijective :
    Function.Injective l.component ∧ Function.Surjective l.component :=
  ⟨(l.chart.simp ()).components_one.comp
      ((zero_comparison l.row ()).1.comp ((iso_inverse l.iso) _ _).1),
    (show Function.Surjective (l.chart.simp ()).to.components from
      (l.chart.simp ()).components_onto).comp
      ((zero_comparison l.row ()).2.comp ((iso_inverse l.iso) _ _).2)⟩

theorem Link.on_name (x : Obj l.row) :
    l.component (l.name.app (dobj l.row x)) =
      (W.obj ()).cls ((l.chart.simp ()).to.app x) := by
  exact congrArg (fun v : Obj (D l.row) =>
    (l.chart.simp ()).to.components (pcMap (inclusion l.row) () v))
    (forth l.iso (dobj l.row x))

theorem Link.class_cell (x : (W.obj ()).obj 0) :
    l.component (l.cell x) = (W.obj ()).cls x :=
  (l.on_name _).trans (congrArg (W.obj ()).cls ((l.chart.simp ()).right x))

theorem Link.hits : Function.Surjective l.cell := by
  intro y
  have surj : ∀ i : (W.obj ()).components, ∃ x, (W.obj ()).cls x = i := by
    intro i
    induction i using Quotient.inductionOn with | _ x => exact ⟨x,rfl⟩
  obtain ⟨x,h⟩ := surj (l.component y)
  exact ⟨x,l.component_bijective.1 ((l.class_cell x).trans h)⟩

theorem Link.same (x y : (W.obj ()).obj 0) :
    l.cell x = l.cell y ↔ (W.obj ()).cls x = (W.obj ()).cls y := by
  rw [← l.class_cell x,← l.class_cell y]
  exact ⟨congrArg l.component,fun h => l.component_bijective.1 h⟩

end
end WeakUnits.Tamsamani.Fibres
