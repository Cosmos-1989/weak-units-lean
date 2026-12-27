module
public import Geometry.Collapse
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

@[expose] public section

/-! # Compatible charts of a singular horn -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

open SSet Convexity
open scoped BigOperators

namespace HornGeometry
variable {n : ℕ} {i j : Fin (n+2)}

/-- Collapse vertex j onto an adjacent vertex, fixing all other vertices. -/
def fold (j : Fin (n+2)) : ⦋n+1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk (show Fin (n+2) →o Fin (n+2) from {
    toFun := fun k => if k = j then ⟨if j.val = 0 then 1 else j.val - 1,by split <;> omega⟩ else k
    monotone' := by
      intro x y h
      by_cases hx : x = j <;> by_cases hy : y = j <;>
        simp only [hx,hy,↓reduceIte,Fin.le_def] <;> first | omega | split_ifs <;> omega
  })

theorem fold_fixed {x : Fin (n+2)} (hx : x ≠ j) : fold j x = x := by
  change (if x = j then _ else x) = x
  simp [hx]

theorem avoids (j : Fin (n+2)) : j ∉ Set.range (fold j) := by
  rintro ⟨x,h⟩
  by_cases hx : x = j
  · subst x
    have e := congrArg Fin.val h
    change (if j = j then _ else j).val = j.val at e
    simp only [↓reduceIte] at e
    split_ifs at e <;> omega
  exact hx ((fold_fixed hx).symm.trans h)

variable {m l : ℕ}

def member (i : Fin (n+2)) (a : ⦋m⦌ ⟶ ⦋n+1⦌) := ∃ j, ∃ _ : j ≠ i, j ∉ Set.range a

def facePoint {a : ⦋m⦌ ⟶ ⦋n+1⦌} (ha : member i a) :
    (Λ[n+1, i] : SSet.{u}) _⦋m⦌ :=
  ⟨stdSimplex.objEquiv.symm a,(mem_horn_iff_notMem_range _ i).mpr ha⟩

variable {B : TopCat.{u}} (h : (Λ[n+1, i] : SSet) ⟶ TopCat.toSSet.obj B)

def value {a : ⦋m⦌ ⟶ ⦋n+1⦌} (ha : member i a) : C(Point m,B) :=
  B.toSSetObjEquiv _ (h.app (op ⦋m⦌) (facePoint ha))

theorem pull {a : ⦋m⦌ ⟶ ⦋n+1⦌} (ha : member i a) (b : ⦋l⦌ ⟶ ⦋m⦌)
    (hb : member i (b ≫ a)) (z : Point l) :
    value h ha (StdSimplex.map b z) = value h hb z := by
  have e := ConcreteCategory.congr_hom (h.naturality b.op) (facePoint ha)
  exact congrArg (fun x => B.toSSetObjEquiv (op ⦋l⦌) x z) e.symm

def chart (hj : j ≠ i) := value h (show member i (fold j) from ⟨j,hj,avoids j⟩)

/-- Compatibility on a face, including all its degeneracies. -/
theorem chart_on {a : ⦋m⦌ ⟶ ⦋n+1⦌} (ha : member i a) (hj : j ≠ i)
    (e : j ∉ Set.range a) (z : Point m) :
    chart h hj (StdSimplex.map a z) = value h ha z := by
  have v : a ≫ fold j = a := by
    ext k
    exact congrArg Fin.val (fold_fixed (fun p => e ⟨k,p⟩))
  unfold chart
  have u := pull h (show member i (fold j) from ⟨j,hj,avoids j⟩)
    a (by rw [v]; exact ha) z
  simpa only [v] using u

end HornGeometry

end
end WeakUnits.Geometry
