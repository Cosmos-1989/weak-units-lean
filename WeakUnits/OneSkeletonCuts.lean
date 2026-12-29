module
public import WeakUnits.PrescribedRecursiveTheorem

@[expose] public section

/-! # A one-edge string has a unique nonconstant cut -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

def const (m : Nat) (t : Fin 2) := (Delta.drop m).comp (Delta.point t)

def Full (i : Delta m 1) := i.app 0 = 0 ∧ i.app (Fin.last m) = 1

theorem dichotomy (i : Delta m 1) : Full i ∨ i = const m (i.app 0) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  apply Delta.ext
  intro a
  change i.app a = i.app 0
  have p := i.mono 0 a (Fin.zero_le _)
  have q := i.mono a (Fin.last m) (Fin.le_last a)
  exact (by decide : ∀ a b c : Fin 2, a ≤ b → b ≤ c → ¬ (a = 0 ∧ c = 1) → b = a)
    _ _ _ p q h

theorem on_pair (i : Delta m 1) (a b : Fin (m+1)) (e : a ≤ b)
    (u : i.app a = 0) (v : i.app b = 1) :
    (Delta.edge a b e).comp i = Delta.ident 1 := by
  apply Delta.ext
  intro j
  rcases two j with rfl|rfl
  · exact u
  exact v

theorem constant_pair (i : Delta m 1) {a b : Fin (m+1)} (e : a ≤ b)
    (t : Fin 2) (u : i.app a = t) (v : i.app b = t) :
    (Delta.edge a b e).comp i = const 1 t := by
  apply Delta.ext
  intro j
  rcases two j with rfl|rfl
  · exact u
  exact v

theorem separate {i j : Delta m 1} (h : Full i) (ne : i ≠ j) :
    ∃ (s : Delta 1 m) (t : Fin 2), s.comp i = Delta.ident 1 ∧ s.comp j = const 1 t := by
  obtain ⟨a,ha⟩ := Classical.not_forall.mp (show ¬ ∀ a, i.app a = j.app a from
    fun u => ne (Delta.ext u))
  rcases two (i.app a) with u|u
  · have b := j.mono a (Fin.last m) (Fin.le_last a)
    rw [u] at ha
    have v := (by decide : ∀ p q : Fin 2, 0 ≠ p → p ≤ q → p = 1 ∧ q = 1) _ _ ha b
    exact ⟨Delta.edge a _ (Fin.le_last a),1,on_pair i _ _ _ u h.2,
      constant_pair j _ _ v.1 v.2⟩
  have b := j.mono 0 a (Fin.zero_le _)
  rw [u] at ha
  have v := (by decide : ∀ p q : Fin 2, 1 ≠ q → p ≤ q → p = 0 ∧ q = 0) _ _ ha b
  exact ⟨Delta.edge 0 a (Fin.zero_le _),0,on_pair i _ _ _ h.1 u,
    constant_pair j _ _ v.1 v.2⟩

end Edges
end
end WeakUnits.Rezk.Kan.MG
