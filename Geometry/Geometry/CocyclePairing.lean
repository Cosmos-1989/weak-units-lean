module
public import Geometry.HomologyClassNaturality

@[expose] public section

/-! # Integral cocycles and split summands with arbitrary coefficients -/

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

def weight (f : Cocycle X) : (complex R X).X 1 ⟶ R :=
  Limits.Sigma.desc (f := fun _ : (diagram X) _⦋1⦌ => R) fun x => f.value x • 𝟙 R

omit [CategoryWithHomology C] in
theorem weight_edge (f : Cocycle X) (x : X.obj 1) :
    simplex R X x ≫ weight R f = f.value x • 𝟙 R :=
  Limits.Sigma.ι_comp_desc _ _

omit [CategoryWithHomology C] in
theorem coclosed (f : Cocycle X) : (complex R X).d 2 1 ≫ weight R f = 0 := by
  apply SSet.chainComplex_hom_ext
  intro x
  change simplex R X x ≫ _ = _
  erw [← Category.assoc, triangle_d (X := X) R x, evaluate_comp, comp_zero]
  have e : (fun a : X.obj 1 => simplex R X a ≫ weight R f) =
      fun a => f.value a • 𝟙 R := funext (weight_edge R f)
  rw [e,ev_scale]
  have k : Integral.Sum.eval f.value (triangleBoundary (X := X) x) = 0 := by
    simpa only [triangleBoundary,Integral.Sum.eval,d₁,sub_eq_add_neg] using f.closed x
  rw [k,zero_smul]

def pair (f : Cocycle X) : hom R X ⟶ R :=
  (complex R X).homologyι 1 ≫
    (complex R X).descOpcycles (i := 1) (weight R f) 2
      (ComplexShape.prev_eq' _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl)) (coclosed R f)

theorem evaluate_pair (a : H₁ X) (f : Cocycle X) :
    ofClass R a ≫ pair R f = f.pair a • 𝟙 R := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  change cycleClass R a ≫ pair R f = Integral.Sum.eval f.value a.chain • 𝟙 R
  rw [pair,← Category.assoc,cycleClass_ι,Category.assoc,p_descOpcycles,chain,evaluate_comp]
  exact (congrArg (fun g => evaluate g a.chain) (funext (weight_edge R f))).trans
    (ev_scale f.value a.chain (𝟙 R))

def summand (a : Integral.Primitive X) : Retract R (hom R X) where
  i := ofClass R (cls a.cycle)
  r := pair R a.cocycle
  retract := by rw [evaluate_pair,a.period,one_zsmul]

end
end WeakUnits.Geometry.IntegralChains
