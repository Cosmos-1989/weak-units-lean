module
public import WeakUnits.AlgebraicSource
public import WeakUnits.PureFibreTests

@[expose] public section

/-! # Strict comparison of two arbitrary diagrams on the algebraic source -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Category Relative RelFun)
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed
open Rewriting.Construction.Tower.Replacement (withHoms)
noncomputable section
variable {J : Category.{0,0}} {R : Target (opposite J) (siteCat 4)}

abbrev Diagram (J : Category.{0,0}) := Ordinary.Fun J source.toCategory

def recDiagram (A : Diagram J) : ModelDiagram J :=
  applyFunctor (C := source) A toRecursive

def cellDiagram (A : ModelDiagram J) : Diagram J :=
  applyFunctor (C := withHoms) A fromRecursive

abbrev Labels (A : Diagram J) (R : Target (opposite J) (siteCat 4)) :=
  Labelled (recDiagram A).strict R

/-- Pointwise presentations of the target. No compatibility is imposed
on their chosen complete models or their comparison maps. -/
def PresentsEach (R : Target (opposite J) (siteCat 4)) : Prop :=
  ∀ a, ∃ T : Pre (theta 4), Outer.CompleteSegal T ∧ Rect.Multi.Top T ∧
    Nonempty (Presents T (R.obj a))

theorem common_of_presentations (p : PresentsEach R) (i : Injective R) :
    Nonempty (Common R) := by
  let X := fun a => (p a).choose
  exact ⟨Common.of_injective i X (fun a => Classical.choice (p a).choose_spec.2.2)
    (fun a => (p a).choose_spec.1) (fun a => (p a).choose_spec.2.1)⟩

/-- Proposition 12.3. The input labellings are arbitrary natural maps
of pure nerves, subject only to the fixed-boundary component tests.
Both maps of the span are strict and natural, with no chosen units. -/
theorem proposition_12_3 (A : Fin 2 → Diagram J) (i : Injective R)
    (p : PresentsEach R) (b : ∀ j, Labels (A j) R)
    (k : ∀ j a, ComponentComparison ((b j).mark a)) :
    ∃ M : Diagram J, ∀ j, Nonempty (WeakChange (C := source) M (A j)) := by
  obtain ⟨H⟩ := common_of_presentations p i
  have t (j) (a) := componentComparison_iff.mp (k j a)
  obtain ⟨M,m⟩ := ModelDiagram.span (fun j => recDiagram (A j)) b H
    ⟨⟨fun a j => (t j a).objects,fun j a => (t j a).arrows,fun j a => (t j a).middle⟩,
      fun j a => (t j a).top,fun j a => (t j a).separates⟩
  refine ⟨cellDiagram M,fun j => ?_⟩
  obtain ⟨f⟩ := m j
  exact ⟨⟨f.val,f.weak,f.natural⟩⟩

end
end WeakUnits.Cells.Algebraic
