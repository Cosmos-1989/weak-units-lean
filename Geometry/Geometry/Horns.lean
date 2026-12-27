module
public import Geometry.Cylinders
public import WeakUnits.PathObjectKan
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

@[expose] public section

/-! # Endpoint cylinders and horn inclusions -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

open MonoidalCategory SSet Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open Pasting PathObject Track

variable {X : Pasting.Simp} {K L : SSet.{u}} {n : ℕ}

def subcomplex (U : Pasting.Sub X) : (diagram X).Subcomplex where
  obj _ := {x | U.has x}
  map a _ h := U.stable (operator a.unop) h

theorem end_iff (t : (Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin 2) :
    t ∈ Λ[1, i].obj (op ⦋n⦌) ↔
      operator (stdSimplex.objEquiv t) = Cylinder.const i n := by
  rw [mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨j,ne,h⟩
    apply Pasting.Arrow.ext
    intro x hx
    let v : Fin (n+1) := ⟨x,Nat.lt_succ_of_le hx⟩
    have e : t v ≠ j := fun w => h ⟨v,w⟩
    change (t v).val = i.val
    omega
  intro h
  let j : Fin 2 := ⟨1 - i.val,by omega⟩
  have ne : j ≠ i := by
    intro e
    have c := congrArg Fin.val e
    change 1 - i.val = i.val at c
    omega
  refine ⟨j,ne,?_⟩
  rintro ⟨v,w⟩
  apply ne
  rw [← w]
  exact Fin.ext (congrArg (fun u => Pasting.Arrow.atV u v.val
    (Nat.le_of_lt_succ v.isLt)) h)

/-- The pushout product theorem from Mathlib gives the whole family
of extension tests with a prescribed initial or final value. -/
theorem lift_end [KanComplex K] (U : L.Subcomplex) (i : Fin 2)
    (a : (U.unionProd Λ[1, i] : SSet) ⟶ K) :
    ∃ d : L ⊗ Δ[1] ⟶ K, (U.unionProd Λ[1, i]).ι ≫ d = a := by
  have sq : CommSq a (U.unionProd Λ[1, i]).ι (terminal.from K) (terminal.from _) := ⟨by simp⟩
  have : HasLiftingProperty (U.unionProd Λ[1, i]).ι (terminal.from K) :=
    (anodyneExtensions_unionProd_ι U _ (anodyneExtensions.horn_ι i))
      _ (mem_fibrations (terminal.from K))
  exact ⟨sq.lift,by simp⟩

end
end WeakUnits.Geometry
