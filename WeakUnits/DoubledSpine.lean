module
public import WeakUnits.DoubledVertex

@[expose] public section

/-! # Ambiguity of a lifted spine simplex is confined to the repeated edge -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Repeat
variable (i : Fin (m+1))

def Inside (a : Delta n (m+1)) :=
  ∀ j, i.val ≤ (a.app j).val ∧ (a.app j).val ≤ i.val+1

theorem only {a b : Delta n (m+1)} (h : Short a) (k : Short b)
    (e : a.comp (dup i) = b.comp (dup i)) (d : a ≠ b) : Inside i a := by
  obtain ⟨j,r⟩ := not_forall.mp (show ¬ ∀ l, a.app l = b.app l from fun g => d (Delta.ext g))
  intro l
  have v (t) := congrArg (fun f => (Delta.app f t).val) e
  have x := v j
  have y := v l
  have p := h j l
  have q := h l j
  have s := k j l
  have t := k l j
  simp only [dup,Delta.comp] at x y
  split at x <;> split at x <;> split at y <;> split at y <;> omega

theorem through {a : Delta n (m+1)} (e : Inside i a) :
    ∃ u : Delta n 1, u.comp (cross i) = a := by
  let u : Delta n 1 := {
    app j := ⟨(a.app j).val-i.val,by have := e j; omega⟩
    mono j k h := by
      have := a.mono j k h
      simp only [Fin.mk_le_mk]
      omega }
  refine ⟨u,Delta.ext ?_⟩
  intro j
  have := e j
  apply Fin.ext
  simp only [u,Delta.comp,cross]
  omega

def StrictAt (x : (layer Z (m+1)).pt () k) :=
  ∃ t : (layer Z 0).pt () k, (act Z (cross i)).app x = (act Z (Delta.drop 1)).app t

theorem read_edge {a : Delta n (m+1)} (x : (layer Z (m+1)).pt () k)
    (t : (layer Z 0).pt () k) (v : (act Z (cross i)).app x = (act Z (Delta.drop 1)).app t)
    (e : Inside i a) : (act Z a).app x = (act Z (Delta.drop n)).app t := by
  obtain ⟨b,rfl⟩ := through i e
  exact (Rows.act_comp Z b (cross i) x).symm.trans ((congrArg (act Z b).app v).trans
    (Rows.act_comp Z b (Delta.drop 1) t))

theorem consistent {a b : Delta n (m+1)} (h : Short a) (k : Short b)
    (e : a.comp (dup i) = b.comp (dup i)) {x : (layer Z (m+1)).pt () l} (v : StrictAt i x) :
    (act Z a).app x = (act Z b).app x := by
  by_cases d : a = b
  · rw [d]
  obtain ⟨t,u⟩ := v
  exact (read_edge i x t u (only i h k e d)).trans (read_edge i x t u (only i k h e.symm (Ne.symm d))).symm

end Repeat

end MG

end
end WeakUnits.Rezk.Kan
