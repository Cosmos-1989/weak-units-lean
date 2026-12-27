module
public import WeakUnits.FixedPathTriangle

@[expose] public section

/-! # A vertical path in a strict hom fibre gives a horizontal right identity triangle -/

namespace WeakUnits.Rezk.Kan.MG.RelativePath
open Tamsamani Transfer
noncomputable section
open Classical
open CSS (row)
open Rows (skip)
open Pin (Miss)
variable {m n k l : Nat} {X : Space.{1} 1} {a : Tuple X 1}

theorem timing₂ : time (skip (2 : Fin 3)) (atTime 1 0) = Delta.point 0 :=
  ite_eq_right (show ¬ Miss (skip (2 : Fin 3)) 1 from fun h => h 1 rfl)

theorem timing₁ : time (skip (1 : Fin 3)) (atTime 1 0) = Delta.point 1 :=
  ite_eq_left (Inner.skip_ne (1 : Fin 3))

theorem timing₀ : time (skip (0 : Fin 3)) (atTime 1 0) = Delta.point 0 :=
  ite_eq_right (show ¬ Miss (skip (0 : Fin 3)) 1 from fun h => h 0 rfl)

theorem last_side (v : (fibre X a).pt () 1) :
    X.res (op ((skip (0 : Fin 3)).comp collapse)) (Delta.point 0) v.val =
      X.res (op (Delta.drop 1)) (Delta.ident 0) (a 1) := by
  have h : X.res (op (Delta.point 1)) (Delta.point 0) v.val = a 1 := by
    refine (v.property.restrict 1 () (Delta.point 0)).trans ?_
    have e : Delta.drop 0 = Delta.ident 0 := (Delta.to_zero _).symm
    rw [e]
    exact X.ident _
  have p : (skip (0 : Fin 3)).comp collapse = (Delta.drop 1).comp (Delta.point 1) :=
    Delta.ext (by decide)
  rw [p]
  exact (X.comp (op (Delta.drop 1)) (op (Delta.point 1)) (Delta.ident 0)
    (Delta.point 0) v.val).symm.trans (congrArg (X.res (op (Delta.drop 1)) (Delta.ident 0)) h)

theorem triangle (d : Fibrant X) (v : (fibre X a).pt () 1) :
    ∃ z : X.pt (key 2) 0,
      X.res (op (skip 2)) (Delta.ident 0) z = (atVertex (fibre X a) 0 v).val ∧
      X.res (op (skip 1)) (Delta.ident 0) z = (atVertex (fibre X a) 1 v).val ∧
      X.res (op (skip 0)) (Delta.ident 0) z =
        X.res (op (Delta.drop 1)) (Delta.ident 0) (a 1) := by
  obtain ⟨z,e⟩ := cap d v
  refine ⟨z,?_,?_,?_⟩
  · rw [e 2,timing₂,show (skip (2 : Fin 3)).comp collapse = Delta.ident 1 from Delta.ext (by decide)]
    rfl
  · rw [e 1,timing₁,show (skip (1 : Fin 3)).comp collapse = Delta.ident 1 from Delta.ext (by decide)]
    rfl
  rw [e 0,timing₀,last_side]

end
end WeakUnits.Rezk.Kan.MG.RelativePath
