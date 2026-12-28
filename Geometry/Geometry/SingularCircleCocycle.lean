module
public import Geometry.IntegerIncrement

@[expose] public section

/-! # A singular integral one-cocycle recording the lifted displacement on the circle -/

namespace WeakUnits.Geometry.IntegralPath
open CategoryTheory Opposite Limits
open SSet Convexity
open scoped Simplicial BigOperators
open Pasting Pasting.Integral
noncomputable section
variable {X Y : Pasting.Simp} {m n : ℕ}

abbrev circle := TopCat.of Circle
abbrev charts := Geometry.singular circle

abbrev chart (s : charts.obj n) : C(Point n,Circle) :=
  circle.toSSetObjEquiv (op ⦋n⦌) s

def weight (s : charts.obj 1) :=
  increment (lift_simplex (chart s)).choose (StdSimplex.single 0) (StdSimplex.single 1)

theorem weight_lift (s : charts.obj 1) (u : C(Point 1,ℝ))
    (e : ∀ x, (u x : Circle) = chart s x) :
    weight s = increment u (StdSimplex.single 0) (StdSimplex.single 1) :=
  increment_eq (fun z => ((lift_simplex (chart s)).choose_spec z).trans (e z).symm) _ _

theorem weight_face (s : charts.obj n) (u : C(Point n,ℝ))
    (e : ∀ x, (u x : Circle) = chart s x) (a : Pasting.Arrow 1 n) :
    weight (charts.act a s) =
      increment u (StdSimplex.single (simplexHom a 0)) (StdSimplex.single (simplexHom a 1)) := by
  let m : C(Point 1,Point n) := ⟨StdSimplex.map (simplexHom a),StdSimplex.continuous_map ℝ _⟩
  refine (weight_lift (charts.act a s) (u.comp m) (fun x => e (m x))).trans ?_
  change turn (u (StdSimplex.map (simplexHom a) (StdSimplex.single 1))) -
    turn (u (StdSimplex.map (simplexHom a) (StdSimplex.single 0))) = _
  rw [StdSimplex.map_single,StdSimplex.map_single]
  rfl

def winding : Cocycle charts where
  value := weight
  closed s := by
    obtain ⟨u,e⟩ := lift_simplex (chart s)
    rw [d₁,weight_face s u e e12,weight_face s u e e02,weight_face s u e e01]
    let k := fun i : Fin 3 => turn (u (StdSimplex.single i))
    change k 2 - k 1 - (k 2 - k 0) + (k 1 - k 0) = 0
    omega

end
end WeakUnits.Geometry.IntegralPath
