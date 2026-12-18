module
public import WeakUnits.ConicalTransport

@[expose] public section

/-! # Lifting a chain of refinements from any of its entries -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {A B : Thin} {p : Map A B} {x y z : A.Obj} {b c : B.Obj}


/-- The two unique lifting properties of a covering of preorders. -/
structure Lifts (p : Map A B) : Prop where
  up : ∀ x b, B.le (p.app x) b → ∃ y, p.app y = b ∧ A.le x y
  down : ∀ x b, B.le b (p.app x) → ∃ y, p.app y = b ∧ A.le y x
  right : ∀ {x y z}, A.le x y → A.le x z → p.app y = p.app z → y = z
  left : ∀ {x y z}, A.le x z → A.le y z → p.app x = p.app y → x = y

namespace Lifts
variable (H : Lifts p)
include H

theorem to_top (h : A.le x z) (k : A.le x y) (v : B.le (p.app y) (p.app z)) : A.le y z := by
  obtain ⟨t,e,q⟩ := H.up y _ v
  cases H.right (A.trans k q) h e
  exact q

theorem lift (s : Simplex B n) (i : Fin (n+1)) (a : A.Obj) (h : p.app a = s.app i) :
    ∃ t : Simplex A n, thenMap t p = s ∧ t.app i = a := by
  let k : Fin (n+1) := ⟨0,Nat.succ_pos _⟩
  obtain ⟨u,e,v⟩ := H.down a (s.app k) (h.symm ▸ s.mono (x := k) (Fin.zero_le i))
  have l (j : Fin (n+1)) := H.up u _ (show B.le (p.app u) (s.app j) from
    e.symm ▸ s.mono (x := k) (Fin.zero_le j))
  have m (j) := (l j).choose_spec
  let t : Simplex A n :=
    ⟨fun j => (l j).choose,fun {j r} w => H.to_top (m r).2 (m j).2 (by
      rw [(m r).1,(m j).1]
      exact s.mono w)⟩
  exact ⟨t,map_eq fun j => (m j).1,H.right (m i).2 v ((m i).1.trans h.symm)⟩

theorem unique {s t : Simplex A n} (i : Fin (n+1))
    (k : thenMap s p = thenMap t p) (h : s.app i = t.app i) : s = t := by
  apply map_eq
  intro j
  have e : p.app (s.app j) = p.app (t.app j) := congrArg (fun u => u.app j) k
  rcases Fin.le_total i (show Fin (n+1) from j) with l|l
  · exact H.right (s.mono l) (h.symm ▸ t.mono (x := i) (y := j) l) e
  exact H.left (s.mono l) (h.symm ▸ t.mono (x := j) (y := i) l) e
end Lifts
end Covering
end WeakUnits.Join
