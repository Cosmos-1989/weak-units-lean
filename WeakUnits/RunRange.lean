module
public import WeakUnits.RunChanges

@[expose] public section

/-! # The range of the positive residual is intrinsic to the composite -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

namespace Runs
variable {l : Nat} {f : Arrow m n} {r : Arrow k n} {u : Arrow m k}

variable {A : Fin m → Type}

theorem change_point (l : Nat) (b : l ≤ k)
    (a : ¬ Occurs u l) (v : Support.Ordinal.Active u) :
    ∃ i j j', Cross u i j ∧ Cross u i j' ∧ j.val+1 = j'.val ∧ j'.val = l := by
  have z : l ≠ 0 := fun e => a ⟨0,_,v.1.trans e.symm⟩
  have w : l < k := Nat.lt_of_le_of_ne b (fun e => a ⟨m,_,v.2.trans e.symm⟩)
  let j' : Fin k := ⟨l,w⟩
  obtain ⟨i,x⟩ := Support.Ordinal.onto v j'
  have q : u.atV i.val (Nat.le_of_lt i.isLt) < l :=
    Nat.lt_of_le_of_ne x.1 fun e => a ⟨_,_,e⟩
  let j : Fin k := ⟨l-1,by omega⟩
  have f : j.val+1 = j'.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero z)
  exact ⟨i,j,j',⟨by dsimp [j]; omega,Nat.lt_trans (Nat.lt_of_succ_le (Nat.le_of_eq f)) x.2⟩,x,f,rfl⟩

variable {p : Profile (u.comp r) A} {t : Profile u A}

theorem range_mark (a : Support.Ordinal.Active u) (h : Increasing r)
    (e : Expanded p t) (b : Separated t) {v} (w : Occurs r v) : Mark p v := by
  obtain ⟨l,z,rfl⟩ := w
  by_cases q : Occurs u l
  · obtain ⟨i,hi,rfl⟩ := q
    exact .inl (occurs (u.comp r) _ hi)
  obtain ⟨i,j,l',x,y,d,rfl⟩ := change_point l z q a
  obtain ⟨v,w,l₁,l₂,g,k⟩ := border h d
  exact .inr ⟨i,v,w,compose_cross x l₁,compose_cross y l₂,g,k,
    fun eq => b i j l' x y d ((e _ _ _ x l₁).symm.trans (eq.trans (e _ _ _ y l₂)))⟩

theorem mark_range (e : Expanded p t) {v} (w : Mark p v) : Occurs r v := by
  rcases w with ⟨i,hi,rfl⟩ | ⟨i,j,l,x,y,g,rfl,h⟩
  · exact occurs r _ (u.bound i hi)
  obtain ⟨s,a,b⟩ := split_cross x
  have z : l.val ≤ r.atV (s.val+1) s.isLt := g ▸ b.2
  rcases Nat.eq_or_lt_of_le z with k|k
  · exact ⟨_,_,k.symm⟩
  have c : Cross r s l := ⟨Nat.le_trans b.1 (Nat.le_of_succ_le (Nat.le_of_eq g)),k⟩
  exact (h ((e _ _ _ a b).trans (e _ _ _ a c).symm)).elim

theorem mark_iff (a : Support.Ordinal.Active u) (h : Increasing r)
    (e : Expanded p t) (b : Separated t) (v) : Occurs r v ↔ Mark p v :=
  ⟨range_mark a h e b,mark_range e⟩

end Runs
end Positive
end WeakUnits.Theta
