module
public import Geometry.IntegralVectors

@[expose] public section

/-! # The two low-dimensional differentials of the unnormalized complex -/

namespace WeakUnits.Geometry.IntegralChains
open CategoryTheory Limits
open scoped Simplicial
open Pasting Pasting.Integral
noncomputable section
universe u v
variable {A B : Type} {M : Type*} [AddCommGroup M]
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : Pasting.Simp} {m n : ℕ} (R : C)

open Integral.Sum
open Pasting.Cylinder (const)

def edgeBoundary (e : X.obj 1) : Integral.Sum (X.obj 0) :=
  .add (.gen (X.act (const 1 0) e)) (.neg (.gen (X.act (const 0 0) e)))

def triangleBoundary (t : X.obj 2) : Integral.Sum (X.obj 1) :=
  .add (.add (.gen (X.act e12 t)) (.neg (.gen (X.act e02 t)))) (.gen (X.act e01 t))

theorem bind_edge (s : Integral.Sum (X.obj 1)) (g : X.obj 0 → ℤ) :
    eval g (s.bind (edgeBoundary (X := X))) = eval (d₀ X g) s := by
  rw [substitute]
  apply congrArg (fun a => eval a s)
  funext x
  simp only [edgeBoundary,eval,sub_eq_add_neg,d₀]

theorem bind_triangle (s : Integral.Sum (X.obj 2)) (g : X.obj 1 → ℤ) :
    eval g (s.bind (triangleBoundary (X := X))) = eval (d₁ X g) s := by
  rw [substitute]
  apply congrArg (fun a => eval a s)
  funext x
  simp only [triangleBoundary,eval,sub_eq_add_neg,d₁]

theorem edge_zero (a : Cycle X) (g : X.obj 0 → M) :
    evaluate g (a.chain.bind (edgeBoundary (X := X))) = 0 :=
  (evaluate_eq (t := .zero) (fun f => (bind_edge (X := X) _ f).trans (a.closed f)) g).trans
    (ev_zero _)

theorem bound (a b : Cycle X) (h : Related a b) :
    ∃ t : Integral.Sum (X.obj 2), ∀ (g : X.obj 1 → M),
      evaluate g a.chain - evaluate g b.chain = evaluate g (t.bind (triangleBoundary (X := X))) := by
  obtain ⟨t,h⟩ := h
  refine ⟨t,fun g => ?_⟩
  have e : ∀ f, eval f (.add a.chain (.neg b.chain)) =
      eval f (t.bind (triangleBoundary (X := X))) := by
    intro f
    rw [bind_triangle,← h,eval,eval,sub_eq_add_neg]
  rw [← evaluate_eq e g,ev_add,ev_neg,sub_eq_add_neg]

omit [HasCoproducts.{0} C] in
theorem evaluate_comp {U V W : C} (g : A → (U ⟶ V)) (s : Integral.Sum A) (k : V ⟶ W) :
    evaluate g s ≫ k = evaluate (fun a => g a ≫ k) s := by
  induction s <;> simp_all only [ev_zero,ev_gen,ev_add,ev_neg,zero_comp,Preadditive.add_comp,
    Preadditive.neg_comp]

theorem evaluate_bind (s : Integral.Sum A) (b : A → Integral.Sum B) (g : B → M) :
    evaluate g (s.bind b) = evaluate (fun a => evaluate g (b a)) s := by
  induction s <;> simp_all only [Integral.Sum.bind,ev_zero,ev_gen,ev_add,ev_neg]

end
end WeakUnits.Geometry.IntegralChains
