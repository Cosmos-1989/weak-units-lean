module
public import WeakUnits.PushoutTest

@[expose] public section

/-! # Pointwise attachment of a simplicial presheaf along a subdiagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

structure Attachment (a : Transform X Y) (b : Transform X Z) (c : Transform Y T)
    (d : Transform Z T) : Prop where
  comm : a.thenMap c = b.thenMap d
  mono : Mono d
  cover : ∀ {x n} (t : (T.obj x).obj n), (∃ z, (d.val x).app z = t) ∨ ∃ y, (c.val x).app y = t
  boundary : ∀ {x n} (y : (Y.obj x).obj n) z, (c.val x).app y = (d.val x).app z →
    ∃ r, (a.val x).app r = y
  separate : ∀ {x n} (y v : (Y.obj x).obj n), (c.val x).app y = (c.val x).app v →
    (¬ ∃ z, (d.val x).app z = (c.val x).app y) → y = v

namespace Attachment
variable {a : Transform X Y} {b : Transform X Z} {c : Transform Y T} {d : Transform Z T}
    (h : Attachment a b c d) {R : Pre C}
include h

theorem pushout : Pushout a b c d := by
  refine ⟨h.comm,?_,?_⟩
  · intro R u v e
    have val {x n} (t : (T.obj x).obj n) : ∃ w : (R.obj x).obj n,
        (∀ y, (c.val x).app y = t → w = (u.val x).app y) ∧
        ∀ z, (d.val x).app z = t → w = (v.val x).app z := by
      by_cases k : ∃ z, (d.val x).app z = t
      · obtain ⟨z,rfl⟩ := k
        refine ⟨_,?_,fun s f => congrArg (v.val x).app (h.mono _ _ f).symm⟩
        intro y r
        obtain ⟨p,rfl⟩ := h.boundary y z r
        have l : (b.val x).app p = z := h.mono _ _ ((apply_eq h.comm p).symm.trans r)
        exact (congrArg (v.val x).app l.symm).trans (apply_eq e p).symm
      obtain ⟨y,rfl⟩ := (h.cover t).resolve_left k
      exact ⟨_,fun s f => congrArg (u.val x).app (h.separate y s f.symm k),
        fun z q => (k ⟨z,q⟩).elim⟩
    let w {x n} (t : (T.obj x).obj n) := (val t).choose
    have l {x n} (y : (Y.obj x).obj n) : w ((c.val x).app y) = (u.val x).app y :=
      (val _).choose_spec.1 y rfl
    have r {x n} (z : (Z.obj x).obj n) : w ((d.val x).app z) = (v.val x).app z :=
      (val _).choose_spec.2 z rfl
    refine ⟨⟨fun x => ⟨w,?_⟩,?_⟩,Transform.ext fun _ _ t => l t,Transform.ext fun _ _ t => r t⟩
    · intro m n f t
      rcases h.cover t with ⟨z,rfl⟩|⟨y,rfl⟩
      · rw [← (d.val x).natural,r,r,(v.val x).natural]
      rw [← (c.val x).natural,l,l,(u.val x).natural]
    intro x y n f t
    change w _ = (R.act f).app (w t)
    rcases h.cover t with ⟨z,rfl⟩|⟨s,rfl⟩
    · rw [← d.natural,r,r,v.natural]
    rw [← c.natural,l,l,u.natural]
  intro R u v l r
  apply Transform.ext
  intro x n t
  rcases h.cover t with ⟨z,rfl⟩|⟨y,rfl⟩
  · exact apply_eq r z
  exact apply_eq l y

end Attachment

end
end SmallObject
end WeakUnits.Theta
