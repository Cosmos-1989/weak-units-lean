module
public import WeakUnits.GlobularGenerators
public import WeakUnits.ResolutionLabels

@[expose] public section

/-! # Consecutive edge and vertex subobjects of an ordinal -/

namespace WeakUnits.Theta.Positive.Rect
open Site SmallObject Entire
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
open Prolong.Full (rows Regular)
open Prolong (Segal graph read)
noncomputable section
variable {C : Cat} {a b m n : Nat} {Y : Pre (delta C)}
namespace Tests

open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
namespace Spine

inductive Piece (a : Nat)
  | vertex (i : Fin (a+1))
  | edge (j : Fin a)

namespace Piece

def len : Piece a → Nat
  | .vertex _ => 0
  | .edge _ => 1

def first : Piece a → Nat
  | .vertex i => i.val
  | .edge j => j.val

def code : (p : Piece a) → Arrow p.len a
  | .vertex i => Arrow.pick i
  | .edge j => (unitStep j).val

theorem short (p : Piece a) : p.len ≤ 1 := by cases p <;> simp [len]

theorem formula (p : Piece a) (i : Nat) (h : i ≤ p.len) :
    p.code.atV i h = p.first+i := by
  cases p with
  | vertex v =>
    change i ≤ 0 at h
    obtain rfl := Nat.eq_zero_of_le_zero h
    rfl
  | edge j =>
    change i ≤ 1 at h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

theorem cancel (p : Piece a) {u v : Arrow m p.len} (e : u.comp p.code = v.comp p.code) :
    u = v := by
  apply Arrow.ext
  intro i h
  have b := congrArg (fun w => Arrow.atV w i h) e
  exact Nat.add_left_cancel ((p.formula _ _).symm.trans (b.trans (p.formula _ _)))

theorem unique {p q : Piece a} (ep : p.len = 1) (eq : q.len = 1)
    (h : p.first = q.first) : p = q := by
  cases p <;> cases q <;> simp only [len,first] at ep eq h ⊢
  all_goals first | contradiction | exact congrArg edge (Fin.ext h) | exact Fin.ext h

theorem overlap {p q : Piece a} (u : Arrow m p.len) (v : Arrow m q.len)
    (e : u.comp p.code = v.comp q.code) (d : p ≠ q) :
    ∃ i : Fin (a+1), u.comp p.code = (Arrow.drop m).comp (Arrow.pick i) := by
  refine ⟨atVertex (u.comp p.code) 0,Arrow.ext ?_⟩
  intro i hi
  change p.code.atV (u.atV i hi) _ = p.code.atV (u.atV 0 (Nat.zero_le m)) _
  have h (j : Nat) (hj : j ≤ m) :
      p.first + u.atV j hj = q.first + v.atV j hj :=
    (p.formula _ _).symm.trans ((congrArg (fun w => Arrow.atV w j hj) e).trans (q.formula _ _))
  refine (p.formula _ (u.bound i hi)).trans (Eq.trans ?_ (p.formula _ (u.bound 0 (Nat.zero_le m))).symm)
  have s := h i hi
  have t := h 0 (Nat.zero_le m)
  have h₁ := u.bound i hi
  have h₂ := v.bound i hi
  have h₃ := u.bound 0 (Nat.zero_le m)
  have h₄ := v.bound 0 (Nat.zero_le m)
  have := p.short
  have w := q.short
  by_cases k : p.len = 1 ∧ q.len = 1 ∧ p.first = q.first
  · exact False.elim (d (unique k.1 k.2.1 k.2.2))
  omega

theorem point {p : Piece a} {u : Arrow m p.len} {i : Fin (a+1)}
    (e : u.comp p.code = (Arrow.drop m).comp (Arrow.pick i)) :
    ∃ j : Fin (p.len+1), u = (Arrow.drop m).comp (Arrow.pick j) ∧ atVertex p.code j = i := by
  let j := atVertex u 0
  have h : atVertex p.code j = i := congrArg (fun v => atVertex v 0) e
  refine ⟨j,p.cancel (e.trans ?_),h⟩
  exact Arrow.ext fun _ _ => congrArg Fin.val h.symm

end Piece

end Spine
end Tests
end
end WeakUnits.Theta.Positive.Rect
