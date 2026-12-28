module
public import Geometry.TriangleOperators

@[expose] public section

/-! # From integral cycles to Mathlib simplicial homology, with coefficients in a preadditive category -/

namespace WeakUnits.Geometry.IntegralChains
open CategoryTheory Limits
open scoped Simplicial
open Pasting Pasting.Integral
noncomputable section
universe u v
variable {A B : Type} {M : Type*} [AddCommGroup M]
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : Pasting.Simp} {m n : ℕ} (R : C)

variable [CategoryWithHomology C]
open HomologicalComplex

abbrev hom (X : Pasting.Simp) := (diagram X).homology R 1
abbrev chain (a : Cycle X) := evaluate (simplex R X) a.chain

omit [CategoryWithHomology C] in
theorem closed (a : Cycle X) : chain R a ≫ (complex R X).d 1 0 = 0 := by
  unfold chain
  rw [evaluate_comp]
  have e (x : X.obj 1) := edge_d R (X := X) x
  exact (congrArg (fun g => evaluate g a.chain) (funext e)).trans
    ((evaluate_bind _ _ _).symm.trans (edge_zero _ _))

omit [CategoryWithHomology C] in
theorem differential (t : Integral.Sum (X.obj 2)) :
    evaluate (simplex R X) t ≫ (complex R X).d 2 1 =
      evaluate (simplex R X) (t.bind (triangleBoundary (X := X))) := by
  rw [evaluate_comp, evaluate_bind]
  exact congrArg (fun g => evaluate g t) (funext (triangle_d R (X := X)))

def cycleClass (a : Cycle X) : R ⟶ hom R X :=
  (complex R X).liftCycles (i := 1) (chain R a) 0 (ComplexShape.next_eq' _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) (closed R a) ≫
    (complex R X).homologyπ 1

theorem cycleClass_ι (a : Cycle X) :
    cycleClass R a ≫ (complex R X).homologyι 1 =
      chain R a ≫ (complex R X).pOpcycles 1 := by
  rw [cycleClass,Category.assoc,homology_π_ι,← Category.assoc,liftCycles_i]

theorem cycleClass_eq {a b : Cycle X} (h : Related a b) :
    cycleClass R a = cycleClass R b := by
  obtain ⟨t,g⟩ := bound (M := R ⟶ (complex R X).X 1) a b h
  have e : chain R a - chain R b =
      evaluate (simplex R X) t ≫ (complex R X).d 2 1 :=
    (g (simplex R X)).trans (differential R (X := X) t).symm
  rw [← cancel_mono ((complex R X).homologyι 1),cycleClass_ι,cycleClass_ι,
    ← sub_eq_zero,← Preadditive.sub_comp,e,Category.assoc,d_pOpcycles,comp_zero]

def ofClass : H₁ X → (R ⟶ hom R X) :=
  Quotient.lift (cycleClass R) (fun _ _ h => cycleClass_eq R h)

theorem ofClass_cls (a : Cycle X) : ofClass R (cls a) = cycleClass R a := rfl

end
end WeakUnits.Geometry.IntegralChains
