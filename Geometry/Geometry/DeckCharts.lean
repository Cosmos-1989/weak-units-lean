module
public import Geometry.FirstLabel
public import Geometry.ConnectedNerves

@[expose] public section

/-! # Equivariant charts of the covering and the distinguished lifts of vertices -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Holonomy

variable {G : Type} [Group G] {m n k : ℕ}

open Prism

theorem translate (a : G) (l : Fin (n+1) → G) (p : Point n) :
    chart (fun i => a * l i) p = a • chart l p := by
  classical
  apply Profile.ext
  funext q g
  change initial _ p q g = initial l p q (a⁻¹ * g)
  obtain ⟨⟨i,w⟩,e⟩ := covers n (p,q)
  change (StdSimplex.map (base i) w,StdSimplex.map (tick i) w) = (p,q) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [initial_grid,initial_grid]
  simp only [Prod.mk.injEq,inv_mul_eq_iff_eq_mul]

def mark (g : G) := chart (n := 0) (fun _ => g) (StdSimplex.single 0)

theorem mark_mul (g h : G) : mark (g * h) = g • mark h :=
  translate g (n := 0) (fun _ => h) _

theorem mark_one (g : G) : g • mark 1 = mark g := by rw [← mark_mul,mul_one]

theorem mark_injective : Function.Injective (mark (G := G)) := by
  intro g h e
  have := (separated (G := G)).isCancelSMul
  exact IsCancelSMul.right_cancel g h (mark (1 : G)) (by rw [mark_one,mark_one,e])

omit [Group G] in
theorem chart_vertex (l : Fin (n+1) → G) (i : Fin (n+1)) :
    chart l (StdSimplex.single i) = mark (l i) := by
  have e := chart_map l (simplexHom (corner i)) (StdSimplex.single 0)
  rw [StdSimplex.map_single] at e
  exact e

theorem orbit_mark (g : G) : proj (mark g) = proj (mark (1 : G)) := by
  rw [← mark_one g,separated.map_smul g]

end Holonomy

end
end WeakUnits.Geometry
