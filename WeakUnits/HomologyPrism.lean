module
public import WeakUnits.HomologyMaps

@[expose] public section

/-! # The two triangles of the prism over an arbitrary edge -/

namespace WeakUnits.Pasting.Integral
open Theta.Strings (endpoints triangle arrow_ext)
open Cylinder (const)
variable {X Y Z : Simp} {A B : Type}

open Integral.Sum
variable {f g : Map X Y}

namespace Prism
abbrev slow := triangle (n := 1) 0 0 1 (by decide) (by decide) (by decide)
abbrev fast := triangle (n := 1) 0 1 1 (by decide) (by decide) (by decide)

def cell (h : Homotopy f g) (e : X.obj 1) : Sum (Y.obj 2) :=
  .add (.gen (h.run (X.act fast e) slow)) (.neg (.gen (h.run (X.act slow e) fast)))

def leg (h : Homotopy f g) (v : X.obj 0) :=
  h.run (X.act (Arrow.drop 1) v) (Arrow.ident 1)

theorem boundary (h : Homotopy f g) (e : X.obj 1) (t : Y.obj 1 → Int) :
    eval (d₁ Y t) (cell h e) =
      t (f.app e) - t (g.app e) + d₀ X (fun v => t (leg h v)) e := by
  have a : e01.comp fast = Arrow.ident 1 := arrow_ext rfl rfl
  have b : e01.comp slow = const 0 1 := arrow_ext rfl rfl
  have c : e02.comp fast = Arrow.ident 1 := arrow_ext rfl rfl
  have d : e02.comp slow = Arrow.ident 1 := arrow_ext rfl rfl
  have u : e12.comp fast = const 1 1 := arrow_ext rfl rfl
  have v : e12.comp slow = Arrow.ident 1 := arrow_ext rfl rfl
  have k (i : Fin 2) : (Arrow.drop 1).comp (const i 0) = const i 1 := rfl
  simp only [cell,eval,d₁,← h.natural,X.comp,a,b,c,d,u,v,X.ident,h.start,h.finish,
    leg,d₀,k]
  omega

theorem eval_plus (s : Sum A) (p q : A → Int) :
    eval (fun a => p a + q a) s = eval p s + eval q s := by
  induction s <;> simp_all only [eval] <;> omega

theorem homologous_images (h : Homotopy f g) (a : Cycle X) :
    Related (a.image f) (a.image g) := by
  refine ⟨bind (cell h) a.chain,fun t => ?_⟩
  simp only [Cycle.image,mapped,substitute,boundary,eval_plus,a.closed,eval_sub,Int.add_zero]

end Prism

theorem invariant (h : Homotopic f g) (u : H₁ X) : push f u = push g u := by
  induction h with
  | step h =>
    refine Quotient.inductionOn u ?_
    exact fun a => equal.mpr (Prism.homologous_images h a)
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

end WeakUnits.Pasting.Integral
