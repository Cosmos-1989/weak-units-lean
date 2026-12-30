module
public import Geometry.PathSpaceClasses
public import Geometry.SupportPullbacks
public import Geometry.Subdivisions

@[expose] public section

/-! # Realized simplicial extensions form the actual point fibre of the fixed-path restriction -/
namespace WeakUnits.Geometry.RelativePaths
open CategoryTheory Opposite
open scoped Simplicial unitInterval
open Pasting Holonomy
open Pasting.Arc (atEnd)
noncomputable section
variable {X Y : Pasting.Simp} {p : Pasting.Map X Y}
    {e : Fin 2 → X.obj 0} {u : Y.obj 1}
open Arc (border across)
open Fillers.FixedMaps (maps push overAt ground restore)
open Theta.Indexed (Extensions)

def pathVertex (e : Fin 2 → X.obj 0) (u : X.obj 1) (h : ∀ j, e j = atEnd u j) :
    (maps (border e)).obj 0 := by
  refine ⟨⟨fun w => X.act w.1 u,fun a w => (X.comp _ _ _).symm⟩,?_⟩
  intro n v w
  refine ⟨?_,rfl⟩
  rintro (rfl|rfl)
  · exact (Arc.pull_end u 0 n).symm.trans (congrArg (fun z => X.constant z n) (h 0).symm)
  · exact (Arc.pull_end u 1 n).symm.trans (congrArg (fun z => X.constant z n) (h 1).symm)

def original (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0) (u : Y.obj 1)
    (h : ∀ j, p.app (e j) = atEnd u j) :=
  pathVertex (fun j => p.app (e j)) u h

theorem read_base (h : ∀ j, p.app (e j) = atEnd u j) :
    ground (original p e u h) = across u := rfl

def fibreIso (h : ∀ j, p.app (e j) = atEnd u j) :
    SimpIso (Extensions p e u) (overAt (Theta.Indexed.endpoints p e) (original p e u h)) :=
  ⟨restore (Theta.Indexed.endpoints p e) (original p e u h),
    Fillers.FixedMaps.forget (Theta.Indexed.endpoints p e) (original p e u h),
    fun _ => rfl,fun _ => rfl⟩

abbrev evaluationPoint (h : ∀ j, p.app (e j) = atEnd u j) :=
  vertex _ (original p e u h)

def solutionFibre (h : ∀ j, p.app (e j) = atEnd u j) :
    space (Extensions p e u) ≃ₜ (restrict p e ⁻¹' {evaluationPoint h}) :=
  (homeo (fibreIso h)).trans
    (SupportChart.fibre (push (Theta.Indexed.endpoints p e)) (original p e u h))

end
end WeakUnits.Geometry.RelativePaths
