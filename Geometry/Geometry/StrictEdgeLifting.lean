module
public import Geometry.RightTriangles
public import Geometry.LocalizationTransport

@[expose] public section

/-! # Exact lifting of prescribed edges by an inner fibration full on the homotopy category -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {x y : X _⦋0⦌}
open SSet.HomotopyCategory (homMk)
open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams Categorical)

/-- Replace a lift of a homotopy class by a lift of a specified representative. -/
theorem lift_representative [InnerFibration p] [Y.Quasicategory] (a : X.Edge x y)
    (b : Y.Edge (p.app _ x) (p.app _ y)) (h : homMk (a.map p) = homMk b) :
    ∃ e : X.Edge x y, e.map p = b := by
  obtain ⟨t⟩ := (comp_iff (f := a.map p) (g := (Edge.id y).map p) (h := b)).mpr
    (by rw [Edge.map_id,HomotopyCategory.homMk_id,Category.comp_id,h])
  let z : Faces X (1 : Fin 3) := fun i _ => if i = 0 then (Edge.id y).edge else a.edge
  have k : Compatible z := by
    apply compatible.mpr
    intro i j hi hj r
    have l : ∀ (i j : Fin 3), i ≠ 1 → j ≠ 1 → i < j → i = 0 ∧ j = 2 := by decide
    obtain ⟨rfl,rfl⟩ := l i j hi hj r
    exact (Edge.id y).src_eq.trans a.tgt_eq.symm
  obtain ⟨q,l,r⟩ := inner_lifts (p := p) (i := (1 : Fin 3)) (by decide) (by decide)
    z k t.simplex (by
      intro j hj
      fin_cases j
      · exact t.d₀.symm
      · exact (hj rfl).elim
      exact t.d₂.symm)
  have d₀ : X.δ 0 q = (Edge.id y).edge := r 0 (by decide)
  have d₂ : X.δ 2 q = a.edge := r 2 (by decide)
  have s : X.δ 1 (X.δ 1 q) = x := by
    refine (X.δ_comp_δ_apply (i := 1) (j := 1) (by decide) q).symm.trans ?_
    exact (congrArg (X.δ 1) d₂).trans a.src_eq
  have v : X.δ 0 (X.δ 1 q) = y := by
    refine (X.δ_comp_δ_apply (i := 0) (j := 0) (by decide) q).trans ?_
    exact (congrArg (X.δ 0) d₀).trans (Edge.id y).tgt_eq
  exact ⟨Edge.mk _ s v,Edge.ext ((SSet.δ_naturality_apply p 1 q).trans
    ((congrArg (Y.δ 1) l).trans t.d₁))⟩

theorem lift_edge_of_full [X.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    [(SSet.mapHomotopyCategory p).Full] (b : Y.Edge (p.app _ x) (p.app _ y)) :
    ∃ e : X.Edge x y, e.map p = b := by
  have h := (mapHomotopyCategory p).map_preimage
    (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) (homMk b)
  obtain ⟨a,r⟩ := SimplicialHo.single (K := X) (x := x) (y := y)
    ((mapHomotopyCategory p).preimage (homMk b))
  exact lift_representative a b (by
    rw [← mapHomotopyCategory_map_homMk,r]
    exact h)

end
end WeakUnits.Geometry.Joyal
