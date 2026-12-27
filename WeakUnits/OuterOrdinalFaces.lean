module
public import WeakUnits.OuterFiltration

@[expose] public section

/-! # Ordinal faces fixing the two initial vertices -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
namespace Faces
variable {d j : Nat}

structure Face (a : Delta m n) : Prop where
  rise : ∀ i j, i < j → a.app i < a.app j
  fixed : ∀ i, i.val ≤ 1 → (a.app i).val = i.val

variable {u : Delta m n} {v : Delta n k} {w : Delta j n}

theorem Face.inj (h : Face u) : Function.Injective u.app := by
  intro i j e
  rcases Nat.lt_trichotomy i.val j.val with t|t|t
  · have := h.rise i j t
    omega
  · exact Fin.ext t
  have := h.rise j i t
  omega

theorem Face.comp (h : Face u) (e : Face v) : Face (u.comp v) :=
  ⟨fun a b l => e.rise _ _ (h.rise a b l),fun i t =>
    (e.fixed _ ((h.fixed i t).symm ▸ t)).trans (h.fixed i t)⟩

theorem Face.lower (h : Face u) (i : Fin (m+1)) : i.val ≤ (u.app i).val := by
  obtain ⟨i,e⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have l := ih (by omega)
    have s := h.rise ⟨i,by omega⟩ ⟨i+1,e⟩ (show i < i+1 by omega)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt l s)

theorem Face.bound (h : Face u) : m ≤ n :=
  Nat.le_trans (h.lower ⟨m,by omega⟩) (Nat.le_of_lt_succ (Fin.isLt _))

theorem Face.small (h : Face u) (i : Fin (m+1)) :
    (u.app i).val ≤ 1 ↔ i.val ≤ 1 :=
  ⟨Nat.le_trans (h.lower i),fun t => (h.fixed i t) ▸ t⟩

theorem Face.factor (a : Face u) (b : Face w)
    (e : ∀ i, ∃ l, w.app l = u.app i) :
    ∃ f : Delta m j, Face f ∧ f.comp w = u := by
  let f (i) := (e i).choose
  have t i : w.app (f i) = u.app i := (e i).choose_spec
  have l (i j) (h : i < j) : f i < f j := by
    have p := a.rise i j h
    apply Classical.byContradiction
    intro q
    have z := w.mono (f j) (f i) (by omega)
    rw [t,t] at z
    omega
  have mono (i j) (h : i ≤ j) : f i ≤ f j := by
    by_cases q : i = j
    · subst j; exact Fin.le_refl _
    exact Fin.le_of_lt (l i j (by omega))
  refine ⟨⟨f,mono⟩,⟨l,?_⟩,Delta.ext t⟩
  intro i g
  have p : (w.app (f i)).val = i.val := (congrArg Fin.val (t i)).trans (a.fixed _ g)
  exact (b.fixed (f i) ((b.small _).mp (p ▸ g))).symm.trans p

end Faces

end Pin

end MG

end
end WeakUnits.Rezk.Kan
