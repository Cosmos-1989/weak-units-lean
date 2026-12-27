module
public import Geometry.DiagramKan
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

@[expose] public section

/-! # Components at any horizontal degree as Mathlib connected components -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

open SSet
variable {A B : Diagram.{u}} {k : ℕ}

abbrev column (A : Diagram.{u}) (k : ℕ) : SSet.{u} := A.obj (op ⦋k⦌)

theorem source (x : (column A k) _⦋1⦌) :
    atVertex (n := 1) (k := 1) (read A) (p := (k,())) 0 x = (column A k).δ 1 x := by
  change (column A k).map (simplex (Delta.point (0 : Fin 2))).op
    ((A.map (𝟙 (op ⦋k⦌))).app _ x) = (column A k).map (SimplexCategory.δ 1).op x
  rw [A.map_id,SimplexCategory.δ_one_eq_const]
  rfl

theorem target (x : (column A k) _⦋1⦌) :
    atVertex (n := 1) (k := 1) (read A) (p := (k,())) 1 x = (column A k).δ 0 x := by
  change (column A k).map (simplex (Delta.point (1 : Fin 2))).op
    ((A.map (𝟙 (op ⦋k⦌))).app _ x) = (column A k).map (SimplexCategory.δ 0).op x
  rw [A.map_id,SimplexCategory.δ_zero_eq_const]
  rfl

theorem edges_iff (x y : (column A k) _⦋0⦌) :
    (edges (read A) (k,())).edge x y ↔ π₀Rel (X := column A k) x y := by
  constructor
  · rintro ⟨z,a,b⟩
    exact ⟨Edge.mk z ((source (A := A) (k := k) z).symm.trans a)
      ((target (A := A) (k := k) z).symm.trans b)⟩
  rintro ⟨e⟩
  exact ⟨e.edge,(source e.edge).trans e.src_eq,(target e.edge).trans e.tgt_eq⟩

def components (A : Diagram.{u}) (k : ℕ) :
    Pc (read A) (k,()) ≃ π₀ (column A k) where
  toFun := Quotient.lift (fun x => π₀.mk (X := column A k) x) (by
    intro x y h
    change WeakUnits.Components.Path _ x y at h
    induction h with
    | step e => exact π₀.sound ((edges_iff (A := A) (k := k) _ _).mp e).some
    | rev _ ih => exact ih.symm
    | concat _ _ h g => exact h.trans g)
  invFun := π₀.lift (fun x => cls (n := 1) (read A) (p := (k,())) x)
    (fun _ _ e => Quotient.sound (WeakUnits.Components.Path.step
      ((edges_iff (A := A) (k := k) _ _).mpr ⟨e⟩)))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := π₀.rec (fun _ => rfl) x

theorem components_natural (f : A ⟶ B) (x : Pc (read A) (k,())) :
    components B k (pcMap (readMap f) (k,()) x) =
      mapπ₀ (f.app (op ⦋k⦌)) (components A k x) := by
  exact Quotient.inductionOn x fun _ => rfl

end
end WeakUnits.Geometry.Bisimplicial
