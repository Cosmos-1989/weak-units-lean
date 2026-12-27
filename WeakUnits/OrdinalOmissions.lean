module
public import WeakUnits.LargeFibrantPowers

@[expose] public section

/-! # Sections of ordinal surjections and factorization through an omitted face -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Rows
variable {a b c d : Nat}

def Onto (f : Delta a b) := Function.Surjective f.app

theorem Onto.pre {g : Delta b c} (f : Delta a b) (h : Onto (f.comp g)) : Onto g :=
  fun i => ⟨_,(h i).choose_spec⟩

theorem Onto.split {f : Delta a b} (h : Onto f) (j : Fin (a+1)) :
    ∃ s : Delta b a, s.comp f = Delta.ident b ∧ s.app (f.app j) = j := by
  let v (i : Fin (b+1)) := if i = f.app j then j else (h i).choose
  have e (i) : f.app (v i) = i := by
    unfold v
    split
    · exact Eq.symm (by assumption)
    exact (h i).choose_spec
  have k (i u) (t : i ≤ u) : v i ≤ v u := by
    by_cases w : i = u
    · exact w ▸ Fin.le_refl _
    apply Classical.byContradiction
    intro m
    have g := f.mono (v u) (v i) (by omega)
    rw [e,e] at g
    omega
  exact ⟨⟨v,k⟩,Delta.ext e,ite_eq_left rfl⟩

theorem rigid {f : Delta a a} (h : Function.Injective f.app) : f = Delta.ident a := by
  have rise (i j : Fin (a+1)) (e : i < j) : (f.app i).val < (f.app j).val := by
    have l := f.mono i j (by omega)
    have r : f.app i ≠ f.app j := fun t => (show i ≠ j by omega) (h t)
    omega
  have lower (j : Nat) (b : j ≤ a) : j ≤ (f.app ⟨j,by omega⟩).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := ih (by omega)
      have t := rise ⟨j,by omega⟩ ⟨j+1,by omega⟩ (show j < j+1 by omega)
      omega
  have upper (j : Nat) (b : j ≤ a) : (f.app ⟨a-j,by omega⟩).val ≤ a-j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := ih (by omega)
      have t := rise ⟨a-(j+1),by omega⟩ ⟨a-j,by omega⟩ (show a-(j+1) < a-j by omega)
      omega
  apply Delta.ext
  intro i
  have t := lower i.val (by omega)
  have u := upper (a-i.val) (by omega)
  rw [show (⟨a-(a-i.val),by omega⟩ : Fin (a+1)) = i from Fin.ext (show a-(a-i.val) = i.val by omega)] at u
  change i.val ≤ (f.app i).val at t
  exact Fin.ext (show (f.app i).val = i.val by omega)

theorem Onto.ident {f : Delta a a} (h : Onto f) : f = Delta.ident a := by
  obtain ⟨s,j,_⟩ := h.split 0
  have k : s = Delta.ident a := rigid (fun {x y} e =>
    (congrArg (fun g : Delta a a => g.app x) j.symm).trans
      ((congrArg f.app e).trans (congrArg (fun g : Delta a a => g.app y) j)))
  subst s
  exact j

def skip (i : Fin (b+2)) : Delta b (b+1) where
  app j := ⟨if j.val < i.val then j.val else j.val+1,by split <;> omega⟩
  mono _ _ _ := by simp only [Fin.mk_le_mk]; split <;> split <;> omega

theorem skip_misses (i : Fin (b+2)) : ¬ Onto (skip i) := by
  intro h
  obtain ⟨j,e⟩ := h i
  have t := congrArg Fin.val e
  simp only [skip] at t
  split at t <;> omega

theorem factor {f : Delta a b} (h : ¬ Onto f) :
    ∃ (d : Nat) (_ : d < b) (g : Delta a d) (j : Delta d b), ¬ Onto j ∧ f = g.comp j := by
  obtain ⟨i,m⟩ := not_forall.mp (show ¬ ∀ i, ∃ j, f.app j = i from h)
  have z (j) : f.app j ≠ i := fun e => m ⟨j,e⟩
  cases b with
  | zero => exact (z 0 (by omega)).elim
  | succ b =>
    let g : Delta a b := {
      app := fun j => ⟨if (f.app j).val < i.val then (f.app j).val else (f.app j).val-1,by
        have t := z j
        split <;> omega⟩
      mono := by
        intro j k h
        have t := z j
        have u := z k
        have w := f.mono j k h
        simp only [Fin.mk_le_mk]
        split <;> split <;> omega }
    refine ⟨b,Nat.lt_succ_self _,g,skip i,skip_misses i,Delta.ext ?_⟩
    intro j
    have t := z j
    apply Fin.ext
    simp only [g,skip,Delta.comp]
    split
    · rfl
    split <;> omega

end Rows

end
end WeakUnits.Rezk.Kan
