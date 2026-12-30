module
public import WeakUnits.IntrinsicBoundaryProducts

@[expose] public section

/-! # Which pairs of fixed boundaries may be composed -/
namespace WeakUnits.StrictTower.Globes.Boundary
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {B B' : (strict 3).Obj} {A A' : (strict 4).Obj}

namespace Ends
variable (i : Fin 4) (p q : Ends B)

/-- The lateral test uses a single face. Parallelism supplies the
other. In the sequential direction the middle three-cells must agree. -/
def Fits : Prop :=
  if h : i.val < 3 then
    endAt 3 3 i.val h true B (p.cell false) = endAt 3 3 i.val h false B (q.cell false)
  else p.cell true = q.cell false

theorem lower_independent (h : i.val < 3) (e d : Bool) :
    endAt 3 3 i.val h e B (p.cell d) = endAt 3 3 i.val h e B (p.cell false) := by
  cases d
  · rfl
  by_cases t : i.val = 2
  · have m : i = (2 : Fin 4) := Fin.ext t
    subst i
    exact (top_end 3 B (p.cell true) e).trans
      ((p.parallel e).symm.trans (top_end 3 B (p.cell false) e).symm)
  have v : i.val < 2 := by omega
  rw [← end_side v e false,← end_side v e false,p.parallel]

theorem fits_iff : Fits i p q ↔ ∃ r, Product i p q r := by
  unfold Fits
  split
  next h =>
    have u : i.val ≠ 3 := by omega
    constructor
    · intro t
      have m (e : Bool) : ∃ c, productAt 3 3 i.val B (p.cell e) (q.cell e) c := by
        apply (fits (Nat.le_refl 3) h).mpr
        rw [lower_independent i p h,lower_independent i q h]
        exact t
      let c := fun e => (m e).choose
      have hc (e : Bool) : productAt 3 3 i.val B (p.cell e) (q.cell e) (c e) :=
        (m e).choose_spec
      have par (e : Bool) : side 3 2 e B (c false) = side 3 2 e B (c true) := by
        by_cases t : i.val = 2
        · have m₀ := hc false
          have m₁ := hc true
          rw [t] at m₀ m₁
          rw [external_faces e (Nat.le_refl 3) m₀,external_faces e (Nat.le_refl 3) m₁]
          cases e
          · exact p.parallel false
          exact q.parallel true
        have w : i.val < 2 := by omega
        have a := lateral (Nat.le_refl 3) w (hc false) e
        rw [p.parallel,q.parallel] at a
        exact (coherent (by decide : 2 ≤ 3) w).unique a
          (lateral (Nat.le_refl 3) w (hc true) e)
      exact ⟨⟨c,par⟩,by rw [Product,ite_eq_right u]; exact hc⟩
    rintro ⟨r,v⟩
    rw [Product,ite_eq_right u] at v
    exact (fits (Nat.le_refl 3) h).mp ⟨_,v false⟩
  next h =>
    have u : i.val = 3 := by omega
    constructor
    · intro t
      let r : Ends B := ⟨fun e => if e then q.cell true else p.cell false,
        fun e => (p.parallel e).trans ((congrArg (side 3 2 e B) t).trans (q.parallel e))⟩
      exact ⟨r,by rw [Product,ite_eq_left u]; exact ⟨t,rfl,rfl⟩⟩
    rintro ⟨r,v⟩
    rw [Product,ite_eq_left u] at v
    exact v.1

def output (h : Fits i p q) : Ends B := ((fits_iff i p q).mp h).choose

theorem output_spec (h : Fits i p q) : Product i p q (output i p q h) :=
  ((fits_iff i p q).mp h).choose_spec

end Ends

end
end WeakUnits.StrictTower.Globes.Boundary
