module
public import WeakUnits.FocusDescent

@[expose] public section

/-! # When a located cut is defined, its two factors compose to the original word -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {G : U.Ends → Type} {x y z t r s u v a b c f g l m : Tile G}

open Band

namespace Focus
open Stage
variable (W : Weight G) (after : Bool)

abbrev holds (x : Tile G) := Valid x (locate W after x)
abbrev index (x : Tile G) := (locate W after x).1.length

theorem dichotomy (x : Tile G) : locate W after x = lost G ∨ holds W after x := by
  refine Tile.induction (F := fun x => locate W after x = lost G ∨ holds W after x)
    (fun g => .inr (valid_base _ _)) (fun h _ _ => .inl (horizontal W after h)) ?_ x
  intro x y z h l r
  unfold holds
  rw [vertical W after h]
  by_cases e : W.count x = 0
  · rw [e]
    rcases r with q|q
    · rw [q]; exact .inl rfl
    exact .inr (valid_right h q)
  rcases l with q|q
  · rw [q,grow,ite_eq_right e]
    exact .inl rfl
  exact .inr (valid_left h e q)

theorem bound (p : holds W after x) : index W after x ≤ area x := by
  rw [Stage.lengths p]
  exact Nat.le_add_right _ _

theorem left_part (p : Vt x y z) (h : W.count x ≠ 0) :
    holds W after z ↔ holds W after x := by
  unfold holds
  rw [vertical W after p]
  refine ⟨fun e => ?_,valid_left p h⟩
  rcases dichotomy W after x with q|q
  · rw [q,grow,ite_eq_right h] at e
    exact nomatch (show (failed : Stage G) = cell z from e)
  exact q

theorem right_part (p : Vt x y z) (h : W.count x = 0) :
    holds W after z ↔ holds W after y := by
  unfold holds
  rw [vertical W after p,h]
  refine ⟨fun e => ?_,valid_right p⟩
  rcases dichotomy W after y with q|q
  · rw [q] at e
    exact nomatch (show (failed : Stage G) = cell z from e)
  exact q

theorem index_left (p : Vt x y z) (h : W.count x ≠ 0) :
    index W after z = index W after x := by
  unfold index
  rw [vertical W after p,grow,ite_eq_right h]

theorem index_right (p : Vt x y z) (h : W.count x = 0) (e : holds W after z) :
    index W after z = area x + index W after y := by
  have a := Stage.lengths e
  have b := Stage.lengths ((right_part W after p h).mp e)
  have f : (locate W after z).2 = (locate W after y).2 := by
    rw [vertical W after p,h]; rfl
  rw [f,area_add _ _ _ p,b] at a
  unfold index
  omega

theorem zero_side {a b : Stage G} (e : mul a b = cell x) (q : a.length = 0) :
    a = blank ∧ b = cell x := by
  cases a with
  | blank => exact ⟨rfl,e⟩
  | failed => contradiction
  | cell y => exact False.elim ((Nat.ne_of_gt (area_pos y)) q)

theorem end_side {a b : Stage G} (e : mul a b = cell x) (q : a.length = area x) :
    a = cell x ∧ b = blank := by
  have v : b.length = 0 := by have := lengths e; omega
  cases b with
  | blank => rw [Stage.right] at e; exact ⟨e,rfl⟩
  | failed => rw [Stage.zero] at e; contradiction
  | cell y => exact False.elim ((Nat.ne_of_gt (area_pos y)) v)

end Focus

end
end WeakUnits.Cells.Plane
