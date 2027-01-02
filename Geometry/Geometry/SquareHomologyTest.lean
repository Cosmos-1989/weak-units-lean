module
public import Geometry.SingularClass
public import WeakUnits.SquareCertificate
public import WeakUnits.StringDivisionIso

@[expose] public section

/-! # Singular and simplicial homology of the square in the complete order complex -/

namespace WeakUnits.Cells.Plane.SquareExample.Check
noncomputable section
open Tiling
open CategoryTheory Opposite
open scoped Simplicial

/-- All nondecreasing flags of labelled nontrivial vertical strings, including
degeneracies. Refinement tests the composite of each consecutive block of rows. -/
abbrev Flag (x : Word) (n : ℕ) :=
  {v : Fin (n+1) → StringOf x // ∀ i j, i ≤ j → ColumnRefines (v i) (v j)}

/-- The whole order complex, with restriction along every simplex operator. -/
def flags (x : Word) : SSet.{0} where
  obj a := Flag x a.unop.len
  map f := ↾fun v => ⟨fun i => v.val (f.unop.toOrderHom i),
    fun _ _ h => v.property _ _ (f.unop.toOrderHom.monotone h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Zcoeff := AddCommGrpCat.of ℤ

/-- Traverse each two-edge segment from L to R, one edge backwards.
Alternate the orientations around the four corners. -/
def perimeter (x : Word) (l r : Bool → Bool → Flag x 1) :
    Zcoeff ⟶ ((flags x).chainComplex Zcoeff).X 1 :=
  let side := fun i k => (flags x).ιChainComplex (R := Zcoeff) (n := 1) (l i k) -
    (flags x).ιChainComplex (R := Zcoeff) (n := 1) (r i k)
  (side false false - side false true) + (side true true - side true false)

/-- Nondecreasing flags are exactly the simplices in the nerve of the
refinement poset. No restriction is imposed on the vertices. -/
private def flagIso (x : Word) :
    Pasting.SimpIso (Bar.nerve (stringCategory x)) (Geometry.fromSet (flags x)) where
  «to» :=
    { app := fun v => ⟨fun i => v.obj i.val (Nat.le_of_lt_succ i.isLt),
        fun i j h => (v.hom i.val j.val h (Nat.le_of_lt_succ j.isLt)).down⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun v =>
        { obj := fun i h => v.val ⟨i,Nat.lt_succ_of_le h⟩
          hom := fun i j a b => ⟨v.property ⟨i,Nat.lt_succ_of_le (Nat.le_trans a b)⟩
            ⟨j,Nat.lt_succ_of_le b⟩ a⟩
          unit := fun _ _ => rfl
          comp := fun _ _ _ _ _ _ => rfl }
      natural := fun _ _ => rfl }
  left := fun _ => rfl
  right := fun _ => rfl

private def coordinatesOnFlags := (intervalIso word).seq (flagIso word)

private def leftFlag (i k : Bool) : Flag word 1 :=
  coordinatesOnFlags.to.app (Pasting.Integral.edge (fromL i k))

private def rightFlag (i k : Bool) : Flag word 1 :=
  coordinatesOnFlags.to.app (Pasting.Integral.edge (fromR i k))

private def squareCycle : Pasting.Integral.Primitive (Geometry.fromSet (flags word)) :=
  (Pasting.Integral.Primitive.mk loop cocycle period).carry coordinatesOnFlags

open Geometry.IntegralChains in
private theorem prescribedChain :
    chain Zcoeff squareCycle.cycle = perimeter word leftFlag rightFlag := by
  change evaluate (simplex Zcoeff (Geometry.fromSet (flags word)))
    (Pasting.Integral.Sum.map coordinatesOnFlags.to.app loop.chain) = _
  rw [evaluate_map]
  simp only [loop,segment,ev_add,ev_neg,ev_gen,perimeter,sub_eq_add_neg]
  rfl

/-- Example 10.2. The displayed perimeter represents a primitive integral
class in the entire string nerve and stays primitive under the realization
unit into singular homology. The equality in opcycles identifies its class. -/
theorem square_homology :
    ∃ x : Word, FixedProducts x ∧ (∀ y z, ¬ H y z x) ∧
    ∃ d : Corners x, d.labels ∧ Function.Injective d.node ∧
    ∃ l r : Bool → Bool → Flag x 1,
      (∀ i k, (l i k).val 0 = d.l k ∧ (l i k).val 1 = d.t i k ∧
        (r i k).val 0 = d.r i ∧ (r i k).val 1 = d.t i k) ∧
      let N := flags x
      let C := N.chainComplex Zcoeff
      let z := perimeter x l r
      z ≫ C.d 1 0 = 0 ∧
      ∃ c : Zcoeff ⟶ N.homology Zcoeff 1,
        c ≫ C.homologyι 1 = z ≫ C.pOpcycles 1 ∧
        (∃ t : N.homology Zcoeff 1 ⟶ Zcoeff, c ≫ t = 𝟙 Zcoeff) ∧
        ∃ s : ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj Zcoeff).obj
            (SSet.toTop.obj N) ⟶ Zcoeff,
          (c ≫ SSet.homologyMap (sSetTopAdj.unit.app N) Zcoeff 1) ≫ s = 𝟙 Zcoeff := by
  let S := Geometry.IntegralChains.summand Zcoeff squareCycle
  let R := Geometry.IntegralPath.Period.realized Zcoeff squareCycle
  refine ⟨word,products,fun _ _ e => seamless e,points,labels,distinct_nodes,
    leftFlag,rightFlag,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,?_,S.i,?_,⟨S.r,S.retract⟩,R.r,R.retract⟩
  · rw [← prescribedChain]
    exact Geometry.IntegralChains.closed Zcoeff squareCycle.cycle
  rw [← prescribedChain]
  exact Geometry.IntegralChains.cycleClass_ι Zcoeff squareCycle.cycle

end
end WeakUnits.Cells.Plane.SquareExample.Check
