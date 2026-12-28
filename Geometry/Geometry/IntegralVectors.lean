module
public import WeakUnits.SquareSummand
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Geometry.Diagrams

@[expose] public section

/-! # Integral chains as finitely supported vectors and evaluation with arbitrary coefficients -/

namespace WeakUnits.Geometry.IntegralChains
open CategoryTheory Limits
open scoped Simplicial
open Pasting Pasting.Integral
noncomputable section
universe u v
variable {A B : Type} {M : Type*} [AddCommGroup M]
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : Pasting.Simp} {m n : ℕ} (R : C)

open Pasting.Integral.Sum

def vector : Integral.Sum A → (A →₀ ℤ)
  | .zero => 0
  | .gen a => Finsupp.single a 1
  | .add s t => vector s + vector t
  | .neg s => -vector s

def evaluate (g : A → M) (s : Integral.Sum A) : M :=
  Finsupp.linearCombination ℤ g (vector s)

theorem ev_zero (g : A → M) : evaluate g .zero = 0 := map_zero _

theorem ev_gen (g : A → M) (a : A) : evaluate g (.gen a) = g a :=
  (Finsupp.linearCombination_single ℤ (v := g) 1 a).trans (one_zsmul _)

theorem ev_add (g : A → M) (s t : Integral.Sum A) :
    evaluate g (.add s t) = evaluate g s + evaluate g t := map_add _ _ _

theorem ev_neg (g : A → M) (s : Integral.Sum A) :
    evaluate g (.neg s) = -evaluate g s := map_neg _ _

theorem evaluate_int (g : A → ℤ) (s : Integral.Sum A) : evaluate g s = eval g s := by
  induction s <;> simp_all only [eval,ev_zero,ev_gen,ev_add,ev_neg]

theorem vector_apply (s : Integral.Sum A) (a : A) :
    vector s a = coefficient s a := by
  classical
  induction s with
  | zero => rfl
  | gen b =>
    simp only [vector,coefficient,eval,Finsupp.single_apply,eq_comm]
  | add s t p q => exact congrArg₂ (· + ·) p q
  | neg s h => exact congrArg Neg.neg h

theorem detect {s t : Integral.Sum A} (h : ∀ f, eval f s = eval f t) :
    vector s = vector t :=
  Finsupp.ext fun a => (vector_apply s a).trans
    ((congrFun (same_coefficients h) a).trans (vector_apply t a).symm)

theorem evaluate_eq {s t : Integral.Sum A} (h : ∀ f, eval f s = eval f t) (g : A → M) :
    evaluate g s = evaluate g t :=
  congrArg (Finsupp.linearCombination ℤ g) (detect h)

theorem evaluate_map (f : A → B) (g : B → M) (s : Integral.Sum A) :
    evaluate g (Integral.Sum.map f s) = evaluate (fun a => g (f a)) s := by
  induction s <;> simp_all only [Integral.Sum.map,Integral.Sum.bind,ev_zero,ev_gen,ev_add,ev_neg]

theorem ev_scale (g : A → ℤ) (s : Integral.Sum A) (a : M) :
    evaluate (fun b => g b • a) s = eval g s • a := by
  induction s <;> simp_all only [eval,ev_zero,ev_gen,ev_add,ev_neg,zero_smul,add_smul,neg_smul]

end
end WeakUnits.Geometry.IntegralChains
