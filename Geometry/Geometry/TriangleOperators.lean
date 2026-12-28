module
public import Geometry.IntegralBoundaries

@[expose] public section

/-! # Explicit face operators on vertices, edges and triangles -/

namespace WeakUnits.Geometry.IntegralChains
open CategoryTheory Limits
open scoped Simplicial
open Pasting Pasting.Integral
noncomputable section
universe u v
variable {A B : Type} {M : Type*} [AddCommGroup M]
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : Pasting.Simp} {m n : ℕ} (R : C)

open Pasting.Cylinder (const)
open SimplexCategory (δ)

theorem endVertex : operator (δ (0 : Fin 2)) = const 1 0 :=
  Pasting.Arrow.ext fun i h => by
    change i ≤ 0 at h
    obtain rfl : i = 0 := by omega
    rfl

theorem startVertex : operator (δ (1 : Fin 2)) = const 0 0 :=
  Pasting.Arrow.ext fun i h => by
    change i ≤ 0 at h
    obtain rfl : i = 0 := by omega
    rfl

theorem lastEdge : operator (δ (0 : Fin 3)) = e12 :=
  Pasting.Arrow.ext fun i h => by
    change i ≤ 1 at h
    have p : i = 0 ∨ i = 1 := by omega
    rcases p with rfl|rfl <;> rfl

theorem longEdge : operator (δ (1 : Fin 3)) = e02 :=
  Pasting.Arrow.ext fun i h => by
    change i ≤ 1 at h
    have p : i = 0 ∨ i = 1 := by omega
    rcases p with rfl|rfl <;> rfl

theorem firstEdge : operator (δ (2 : Fin 3)) = e01 :=
  Pasting.Arrow.ext fun i h => by
    change i ≤ 1 at h
    have p : i = 0 ∨ i = 1 := by omega
    rcases p with rfl|rfl <;> rfl

theorem simplex_face (x : X.obj (n+1)) (i : Fin (n+2)) :
    (diagram X).δ i x = X.act (operator (δ i)) x := rfl

abbrev complex (X : Pasting.Simp) := (diagram X).chainComplex R
abbrev simplex (X : Pasting.Simp) {n : ℕ} (x : X.obj n) :
    R ⟶ (complex R X).X n := (diagram X).ιChainComplex (n := n) x

theorem edge_d (x : X.obj 1) :
    simplex R X x ≫ (complex R X).d 1 0 =
      evaluate (simplex R X) (edgeBoundary (X := X) x) := by
  refine ((diagram X).ιChainComplex_d R (n := 0) x).trans ?_
  rw [Fin.sum_univ_two]
  simp only [simplex_face,endVertex,startVertex,edgeBoundary,ev_add,ev_neg,ev_gen]
  simp [simplex]

theorem triangle_d (x : X.obj 2) :
    simplex R X x ≫ (complex R X).d 2 1 =
      evaluate (simplex R X) (triangleBoundary (X := X) x) := by
  refine ((diagram X).ιChainComplex_d R (n := 1) x).trans ?_
  rw [Fin.sum_univ_three]
  simp only [simplex_face,lastEdge,longEdge,firstEdge,triangleBoundary,ev_add,ev_neg,ev_gen]
  simp [simplex]

end
end WeakUnits.Geometry.IntegralChains
