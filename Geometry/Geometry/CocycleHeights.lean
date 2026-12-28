module
public import Geometry.SingularCircleCocycle

@[expose] public section

/-! # Heights of ordered vertices of a simplex for a simplicial integral cocycle -/

namespace WeakUnits.Geometry.IntegralPath
open CategoryTheory Opposite Limits
open SSet Convexity
open scoped Simplicial BigOperators
open Pasting Pasting.Integral
noncomputable section
variable {X Y : Pasting.Simp} {m n : ℕ}

namespace Period
open Theta.Strings (endpoints triangle arrow_ext)
variable (w : Cocycle X)

def line (i j : Fin (n+1)) (e : i ≤ j) : Pasting.Arrow 1 n :=
  endpoints i.val j.val e (Nat.le_of_lt_succ j.isLt)

def height (s : X.obj n) (i : Fin (n+1)) : ℤ :=
  w.value (X.act (line 0 i (Fin.zero_le i)) s)

theorem sum_edge (s : X.obj n) (i j : Fin (n+1)) (h : i ≤ j) :
    height w s j = height w s i + w.value (X.act (line i j h) s) := by
  let t := triangle (n := n) 0 i.val j.val (Nat.zero_le _) h (Nat.le_of_lt_succ j.isLt)
  have e := w.closed (X.act t s)
  simp only [d₁,X.comp] at e
  have u : e12.comp t = line i j h := arrow_ext rfl rfl
  have v : e02.comp t = line 0 j (Fin.zero_le _) := arrow_ext rfl rfl
  have k : e01.comp t = line 0 i (Fin.zero_le _) := arrow_ext rfl rfl
  rw [u,v,k] at e
  unfold height
  omega

theorem zero_height (s : X.obj n) : height w s 0 = 0 := by
  have p : height w s 0 = height w s 0 + height w s 0 := sum_edge w s 0 0 le_rfl
  omega

theorem edge_height (s : X.obj 1) : height w s 1 = w.value s := by
  unfold height
  have h : line (0 : Fin 2) 1 (Fin.zero_le 1) = Pasting.Arrow.ident 1 := arrow_ext rfl rfl
  rw [h,X.ident]

theorem change_origin (s : X.obj n) (f : Pasting.Arrow m n) (i : Fin (m+1)) :
    height w s (simplexHom f i) =
      height w s (simplexHom f 0) + height w (X.act f s) i := by
  have h : simplexHom f 0 ≤ simplexHom f i :=
    (simplexHom f).toOrderHom.monotone (Fin.zero_le _)
  rw [sum_edge w s _ _ h]
  congr 1
  unfold height
  rw [X.comp]
  exact congrArg (fun p => w.value (X.act p s)) (arrow_ext rfl rfl)

end Period

end
end WeakUnits.Geometry.IntegralPath
