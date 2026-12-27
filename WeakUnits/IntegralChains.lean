module
public import WeakUnits.WreathIntervals
public import WeakUnits.SimplicialHomotopy

@[expose] public section

/-! # Finite integral chains and their evaluation on cochains -/

namespace WeakUnits.Pasting.Integral
open Theta.Strings (endpoints triangle arrow_ext)
open Cylinder (const)
variable {X Y Z : Simp} {A B : Type}

/-- Formal finite sums, with equality of the represented chains tested by
evaluation. In particular the characteristic function of any one simplex
recovers its integer coefficient, including multiplicities. -/
inductive Sum (A : Type) : Type
  | zero
  | gen (a : A)
  | add (s t : Sum A)
  | neg (s : Sum A)

namespace Sum

def eval (g : A → Int) : Sum A → Int
  | .zero => 0
  | .gen a => g a
  | .add a b => eval g a + eval g b
  | .neg a => -eval g a

def bind (f : A → Sum B) : Sum A → Sum B
  | .zero => .zero
  | .gen a => f a
  | .add a b => .add (bind f a) (bind f b)
  | .neg a => .neg (bind f a)

def map (f : A → B) := bind (fun a => gen (f a))

theorem substitute (f : A → Sum B) (g : B → Int) (s : Sum A) :
    eval g (bind f s) = eval (fun x => eval g (f x)) s := by
  induction s <;> simp_all only [bind,eval]

theorem mapped (f : A → B) (g : B → Int) (s : Sum A) :
    eval g (map f s) = eval (fun x => g (f x)) s :=
  substitute _ g s

theorem eval_zero (s : Sum A) : eval (fun _ => 0) s = 0 := by
  induction s <;> simp_all [eval]

theorem eval_sub (s : Sum A) (f g : A → Int) :
    eval (fun x => f x - g x) s = eval f s - eval g s := by
  induction s <;> simp_all only [eval] <;> omega

open Classical in
noncomputable def coefficient (s : Sum A) (x : A) : Int :=
  eval (fun a => if a = x then 1 else 0) s

theorem same_coefficients {s t : Sum A} (e : ∀ f, eval f s = eval f t) :
    coefficient s = coefficient t := funext (fun _ => e _)

end Sum

/-- Restrictions of a triangle to edges 01, 12 and 02. -/
abbrev e01 := endpoints (n := 2) 0 1 (by decide) (by decide)
abbrev e12 := endpoints (n := 2) 1 2 (by decide) (by decide)
abbrev e02 := endpoints (n := 2) 0 2 (by decide) (by decide)

def d₀ (X : Simp) (g : X.obj 0 → Int) (a : X.obj 1) :=
  g (X.act (const 1 0) a) - g (X.act (const 0 0) a)

def d₁ (X : Simp) (g : X.obj 1 → Int) (a : X.obj 2) :=
  g (X.act e12 a) - g (X.act e02 a) + g (X.act e01 a)

theorem square_zero (g : X.obj 0 → Int) (a : X.obj 2) : d₁ X (d₀ X g) a = 0 := by
  simp only [d₁,d₀,X.comp]
  change g (X.act (Arrow.pick (2 : Fin 3)) a) - g (X.act (Arrow.pick (1 : Fin 3)) a) -
    (g (X.act (Arrow.pick (2 : Fin 3)) a) - g (X.act (Arrow.pick (0 : Fin 3)) a)) +
    (g (X.act (Arrow.pick (1 : Fin 3)) a) - g (X.act (Arrow.pick (0 : Fin 3)) a)) = 0
  omega

end WeakUnits.Pasting.Integral
