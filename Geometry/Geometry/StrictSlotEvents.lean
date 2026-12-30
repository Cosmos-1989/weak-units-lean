module
public import Geometry.IntrinsicSlotCategory

@[expose] public section

/-! # An active refinement over a given base map exists uniquely exactly when the finer slots contain every nontrivial restricted cut -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open StrictTower StrictComputad Universal
open Rewriting (planeBook spaceBook)
noncomputable section
variable (P : Globes.Internal.Computad)
namespace Plane
variable (x : (Globes.cells 3 2).obj P.H)

abbrev regions := Planar.fibres (P.planar x)

abbrev eventDiagram : PlaneCuts.Base P x ⥤ Cat.{0,0} :=
  index P x ⋙ internalDiagram (regions P x)

def by_events :
    IsoCat (All P (P.planeArrow x)) (Grothendieck (eventDiagram P x)) :=
  chartIso (regions P x) (index P x) (lemma_4_1 P x)

theorem by_events_projection :
    (by_events P x).functor ⋙ Grothendieck.forget (eventDiagram P x) = PlaneCuts.forgetCuts P x :=
  (same_base (regions P x) (index P x) (lemma_4_1 P x)).trans (projection P x)

theorem unique_lift {p q : All P (P.planeArrow x)}
    (d : ((by_events P x).functor.obj p).base ⟶ ((by_events P x).functor.obj q).base) :
    (∃! f : p ⟶ q, ((by_events P x).functor.map f).base = d) ↔
      Keeps (regions P x) (index P x)
        (p := (by_events P x).functor.obj p) (q := (by_events P x).functor.obj q) d := by
  rw [← lift_iff (regions P x) (index P x) (by_events P x)]
  exact ⟨fun h => h.exists,fun ⟨f,t⟩ => ⟨f,t,fun g _ => thin P _ g f⟩⟩

end Plane

namespace Space
variable (x : (Globes.cells 3 3).obj P.T)

abbrev regions := Spatial.fibres (P.spatial x)

abbrev eventDiagram : VolumeCuts.Base P x ⥤ Cat.{0,0} :=
  index P x ⋙ internalDiagram (regions P x)

def by_events :
    IsoCat (All P (P.volume x)) (Grothendieck (eventDiagram P x)) :=
  chartIso (regions P x) (index P x) (lemma_4_1 P x)

theorem by_events_projection :
    (by_events P x).functor ⋙ Grothendieck.forget (eventDiagram P x) = VolumeCuts.forgetCuts P x :=
  (same_base (regions P x) (index P x) (lemma_4_1 P x)).trans (projection P x)

theorem unique_lift {p q : All P (P.volume x)}
    (d : ((by_events P x).functor.obj p).base ⟶ ((by_events P x).functor.obj q).base) :
    (∃! f : p ⟶ q, ((by_events P x).functor.map f).base = d) ↔
      Keeps (regions P x) (index P x)
        (p := (by_events P x).functor.obj p) (q := (by_events P x).functor.obj q) d := by
  rw [← lift_iff (regions P x) (index P x) (by_events P x)]
  exact ⟨fun h => h.exists,fun ⟨f,t⟩ => ⟨f,t,fun g _ => thin P _ g f⟩⟩

end Space

end
end WeakUnits.Geometry.Subdivision.SlotCuts
