module
public import Geometry.WhiskeredAction
public import Geometry.RightTriangles

@[expose] public section

/-! # Representing every transformation class by a directed prism -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {d : Δ[1] ⊗ X ⟶ Y} {s t : X ⟶ Y} {f : named s ⟶ named t}

/-- The simplicial endpoints agree with the endpoints of the class. -/
theorem endpoints (p : Represents f (directed d)) :
    endAt _ 0 ≫ d = s ∧ endAt _ 1 ≫ d = t := by
  obtain ⟨e,h,_⟩ := p
  constructor
  · apply (vertices X Y).injective
    rw [← directed_end,← h]
    exact e.src_eq
  · apply (vertices X Y).injective
    rw [← directed_end,← h]
    exact e.tgt_eq

theorem represents_of_ends (l : endAt _ 0 ≫ d = s) (r : endAt _ 1 ≫ d = t) :
    ∃ f : named s ⟶ named t, Represents f (directed d) := by
  let e : (diagrams X Y).Edge (vertices X Y s) (vertices X Y t) :=
    Edge.mk (directed d) ((directed_end _ 0).trans (congrArg (vertices X Y) l))
      ((directed_end _ 1).trans (congrArg (vertices X Y) r))
  exact ⟨homMk e,e,rfl,rfl⟩

theorem directed_exists [Y.Quasicategory] {a b : Diag X Y} (h : a ⟶ b) :
    ∃ p : Δ[1] ⊗ X ⟶ Y, Represents h (directed p) := by
  have := diagrams_quasi X Y
  obtain ⟨e,rfl⟩ := single (K := diagrams X Y) (x := objEquiv a) (y := objEquiv b) h
  obtain ⟨p,d⟩ := (directedEquiv X Y).surjective e.edge
  exact ⟨p,e,d.symm,rfl⟩

theorem Represents.pre {a b : Diag X Y} {h : a ⟶ b} (p : Represents h (directed d))
    (i : Z ⟶ X) :
    Represents ((pull i Y).map h) (directed (Δ[1] ◁ i ≫ d)) := by
  rw [← directed_restrict]
  exact p.map _

end
end WeakUnits.Geometry.Joyal.Flow
