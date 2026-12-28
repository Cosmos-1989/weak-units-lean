module
public import Geometry.UniversalCylinderRealization
public import Geometry.NamedReduction
public import Geometry.GeometricPasting
public import WeakUnits.StrictCentre
public import WeakUnits.CoherentUniversalTheorem

@[expose] public section

/-! # Stationary contractions onto prescribed comparisons after geometric realization -/

namespace WeakUnits.Geometry.Localization.Wreath.Cylinders
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Change)
open Theta Theta.Site Theta.Positive
open Theta.Direct (spaces space_laws space_ids backward)
open WeakUnits.Cells WeakUnits.Cells.Algebraic WeakUnits.Cells.Native
open Sites.MarkedCompletion
open scoped WeakUnits.Geometry.Strings
open scoped unitInterval
open Pasting.Fillers (basepoint terminate)
open Direct (UniversalRealization)

variable {X : Pasting.Simp}

def Stationary (x : X.obj 0) : Prop :=
  ∃ h : C(space X,C(I,space X)), (∀ y, h y 0 = Geometry.vertex X x) ∧
    (∀ y, h y 1 = y) ∧ ∀ t, h (Geometry.vertex X x) t = Geometry.vertex X x

theorem stationary {x : X.obj 0} (c : Pasting.Contraction (terminate X))
    (e : c.sectionMap = basepoint x) : Stationary (X := X) x := by
  let s := Fibrewise.realize_split c
  have h (d : space (Pasting.discrete Unit)) : s.sectionMap d = Geometry.vertex X x := by
    change Geometry.realize c.sectionMap d = _
    rw [e]
    have a : d = Geometry.vertex (Pasting.discrete Unit) () := by
      apply (ComponentsOfSpace.discreteHomeo (Fibrewise.points Unit)).injective
      exact Subsingleton.elim (α := Unit) _ _
    rw [a]
    exact (atSimplex_map (n := 0) (basepoint x) () _).trans
      (congrArg (Geometry.vertex X) (X.constant_zero x))
  refine ⟨s.move,fun y => (s.start y).trans (h _),s.finish,?_⟩
  intro t
  rw [← h (Geometry.vertex _ ())]
  exact s.fixed _ _

variable {R : UniversalRealization} (w : R.Strict) {J : Ordinary.Category.{0,0}}
  (P : Ordinary.Fun J source.toCategory)

theorem based :
    Stationary (X := R.coherent P) (w.centre P) := by
  obtain ⟨c,e⟩ := w.contraction P
  exact stationary c e

def selected : model.Strict :=
  ⟨toCylinders,fun _ => rfl⟩

theorem selected_fixed :
    Stationary (X := model.coherent P) (selected.centre P) :=
  based selected P

end
end WeakUnits.Geometry.Localization.Wreath.Cylinders
