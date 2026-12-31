module
public import WeakUnits.SquareFactorOrder
public import WeakUnits.RelabelledCuts

@[expose] public section

/-! # Transporting positions by the literal transpositions of exchange squares -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders Marked Cutting
variable {P : Rules} {Z : Three P} {I : Type}
variable {l k m : Steps3 Z}
def crossing {I : Type} (a b c d : I × Action Z) :=
  ExchangePair a.2 b.2 c.2 d.2 ∧ a.1 = d.1 ∧ b.1 = c.1

def tracks (l : List (Action Z)) (w : List (Fin l.length)) (k : List (Action Z)) :=
  ∃ t, Locked crossing [] ((List.finRange l.length).zip l) t ∧
    t.map Prod.snd = k ∧ t.map Prod.fst = w

def earlier (l : List (Action Z)) (i j : Fin l.length) :=
  ∀ w k, tracks l w k → w.idxOf i < w.idxOf j

variable {s t : Script Z I}

theorem crossing_move {n} (h : Adjacent crossing n s t) : Move s t := by
  cases h with
  | @swap p q a b c d e =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    obtain ⟨u,c⟩ := c
    obtain ⟨v,d⟩ := d
    obtain ⟨r,rfl,rfl⟩ := e
    induction p with
    | nil => exact .first _ _ _ (swap_iff.mp r)
    | cons x p ih => exact .later x ih

theorem moving (h : Move s t) : ∃ n, Adjacent crossing n s t := by
  induction h with
  | first i j l f => exact ⟨_,.swap [] l ⟨swap_iff.mpr f,rfl,rfl⟩⟩
  | later x _ ih =>
    obtain ⟨_,h⟩ := ih
    cases h with
    | swap p q e => exact ⟨_,.swap (x::p) q e⟩

theorem crossing_path : Locked crossing [] s t ↔ Reach s t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | one h _ => exact .step (crossing_move h)
    | trans _ _ f g => exact f.trans g
  rintro ⟨n,p⟩
  induction p with
  | done => exact .refl _
  | next a _ _ ih =>
    obtain ⟨_,e⟩ := moving a
    exact .trans (.one e (by simp)) ih

end WeakUnits.Rewriting.Syntax
