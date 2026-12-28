module
public import Geometry.FullEdgeLifting
public import Geometry.QuasiUniversalProperty

@[expose] public section

/-! # Lifting a directed transformation through a monomorphic localization with fixed end functors -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {x y : X _⦋0⦌}
open SSet.HomotopyCategory (homMk)
open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams Categorical)

open WeakUnits.Geometry.Joyal.Prism (endAt)

theorem Marked.IsLocalization.directed_extension {W : X _⦋1⦌ → Prop} [Mono p]
    (h : Marked.IsLocalization W p) [Z.Quasicategory]
    (f g : Y ⟶ Z) (u : Δ[1] ⊗ X ⟶ Z)
    (l : endAt X 0 ≫ u = p ≫ f) (r : endAt X 1 ≫ u = p ≫ g) :
    ∃ v : Δ[1] ⊗ Y ⟶ Z, endAt Y 0 ≫ v = f ∧ endAt Y 1 ≫ v = g ∧
      Δ[1] ◁ p ≫ v = u := by
  let e : (diagrams X Z).Edge (((pre p).app Z).app _ (vertices Y Z f))
      (((pre p).app Z).app _ (vertices Y Z g)) :=
    Edge.mk (directed u)
      ((directed_end u 0).trans ((congrArg (vertices X Z) l).trans (vertices_pre p f).symm))
      ((directed_end u 1).trans ((congrArg (vertices X Z) r).trans (vertices_pre p g).symm))
  let _ := SimplicialHo.diagrams_quasi X Z
  let _ := SimplicialHo.diagrams_quasi Y Z
  let _ := SimplicialHo.restrict_inner p Z
  obtain ⟨d,s⟩ := lift_edge_full_image (P := Marked.selected W Z)
    (Marked.restrict h.arrows Z) (h.universal Z) (Marked.restrict_inclusion h.arrows Z) e
  obtain ⟨v,w⟩ := (directedEquiv Y Z).surjective d.edge
  change directed v = d.edge at w
  refine ⟨v,(vertices Y Z).injective ?_,(vertices Y Z).injective ?_,
    (directedEquiv X Z).injective ?_⟩
  · rw [← directed_end,w]
    exact d.src_eq
  · rw [← directed_end,w]
    exact d.tgt_eq
  change directed (Δ[1] ◁ p ≫ v) = directed u
  rw [← directed_restrict,w]
  exact congrArg Edge.edge s

end
end WeakUnits.Geometry.Joyal
