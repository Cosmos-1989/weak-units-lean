module
public import WeakUnits.Enumerate

@[expose] public section

/-! # Complete ordinal of cuts, including the two endpoints

When a slot has no events its ordinal has a single vertex.
-/
namespace WeakUnits.Cutting
open Join Orders Factorizations
variable {E : Type} {R : E → E → Prop} {P : E → Prop}
  {l : List (E → Bool)} {F : Levels R P} {m n : Nat}

noncomputable def total (P : E → Prop) (x : E) : Bool := by
  classical
  exact decide (P x)

theorem total_iff {x : E} : total P x = true ↔ P x := by simp [total]

def zero (_ : E) := false

theorem levels_bounds {p : E → Bool} (h : F.has p) :
    StrictSub zero p ∧ StrictSub p (total P) := by
  obtain ⟨⟨x,_,a⟩,⟨y,b,c⟩⟩ := F.across h
  exact ⟨⟨fun _ t => False.elim (Bool.false_ne_true t),fun e =>
    Bool.false_ne_true ((congrFun e x).trans a)⟩,fun u v => total_iff.mpr (F.support h u v),
    fun e => Bool.false_ne_true (c.symm.trans ((congrFun e y).trans (total_iff.mpr b)))⟩

structure Scale (F : Levels R P) (n : Nat) where
  cut : ∀ i, i ≤ n → E → Bool
  first : cut 0 (Nat.zero_le _) = zero
  last : cut n (Nat.le_refl _) = total P
  order : ∀ i j hi hj, Included (cut i hi) (cut j hj) ↔ i ≤ j
  inner : ∀ p, F.has p ↔ ∃ i, ∃ h : i < n, 0 < i ∧ cut i (Nat.le_of_lt h) = p

namespace Scale
variable (A : Scale F n)

theorem inj {i j} {hi : i ≤ n} {hj : j ≤ n} (e : A.cut i hi = A.cut j hj) : i = j := by
  apply Nat.le_antisymm
  · apply (A.order _ _ hi hj).mp
    rw [e]
    exact fun _ => id
  apply (A.order _ _ hj hi).mp
  rw [e]
  exact fun _ => id

theorem bound (i) (hi : i ≤ n) (x) (h : A.cut i hi x = true) : P x := by
  have u := (A.order i n hi (Nat.le_refl _)).mpr hi x h
  rw [A.last] at u
  exact total_iff.mp u

theorem occurs (p : E → Bool) :
    (∃ i, ∃ h : i ≤ n, A.cut i h = p) ↔ p = zero ∨ p = total P ∨ F.has p := by
  constructor
  · rintro ⟨i,h,rfl⟩
    by_cases u : i = 0
    · subst i
      exact .inl A.first
    by_cases v : i = n
    · subst i
      exact .inr (.inl A.last)
    exact .inr (.inr ((A.inner _).mpr ⟨i,by omega,by omega,rfl⟩))
  rintro (rfl|rfl|hp)
  · exact ⟨_,_,A.first⟩
  · exact ⟨_,_,A.last⟩
  obtain ⟨i,h,_,rfl⟩ := (A.inner p).mp hp
  exact ⟨_,_,rfl⟩

theorem internal (i) (hi : i ≤ n) (nontriv : Across P (A.cut i hi)) : F.has (A.cut i hi) := by
  rcases (A.occurs _).mp ⟨i,hi,rfl⟩ with u|u|u
  · obtain ⟨x,_,v⟩ := nontriv.1
    exact False.elim (Bool.false_ne_true ((congrFun u.symm x).trans v))
  · obtain ⟨y,b,c⟩ := nontriv.2
    exact False.elim (Bool.false_ne_true (c.symm.trans ((congrFun u y).trans (total_iff.mpr b))))
  exact u

noncomputable def nil (F : Levels R P) (h : ∀ x, ¬ P x) : Scale F 0 where
  cut _ _ := zero
  first := rfl
  last := funext fun x => Bool.eq_iff_iff.mpr (by simp [zero,total_iff,h])
  order i j hi _ := ⟨fun _ => by omega,fun _ _ => id⟩
  inner p := by
    constructor
    · intro e
      obtain ⟨x,a,_⟩ := (F.across e).1
      exact False.elim (h x a)
    rintro ⟨i,e,_⟩
    omega

theorem sorted (u : Lists F l) (pos : ∃ x, P x) :
    (zero :: (l ++ [total P])).Pairwise StrictSub := by
  rw [List.pairwise_cons,List.pairwise_append]
  refine ⟨?_,u.ordered,by simp,?_⟩
  · intro q h
    rcases List.mem_append.mp h with t|t
    · exact (levels_bounds ((u.mem _).mp t)).1
    obtain rfl := List.mem_singleton.mp t
    obtain ⟨x,hx⟩ := pos
    exact ⟨fun _ v => False.elim (Bool.false_ne_true v),
      fun e => Bool.false_ne_true ((congrFun e x).trans (total_iff.mpr hx))⟩
  intro p a q b
  obtain rfl := List.mem_singleton.mp b
  exact (levels_bounds ((u.mem _).mp a)).2

theorem ordered {i j} (u : l.Pairwise StrictSub) (hi : i < l.length) (hj : j < l.length) :
    Included l[i] l[j] ↔ i ≤ j := by
  have v := List.pairwise_iff_getElem.mp u
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro lt
    have k := v j i hj hi lt
    exact k.2 (funext fun x => Bool.eq_iff_iff.mpr ⟨k.1 x,h x⟩)
  intro h
  rcases Nat.eq_or_lt_of_le h with rfl|t
  · exact fun _ => id
  exact (v i j hi hj t).1

noncomputable def ofLists (u : Lists F l) (pos : ∃ x, P x) : Scale F (l.length + 1) where
  cut i hi := (zero :: (l ++ [total P]))[i]'(by simp; omega)
  first := rfl
  last := by simp
  order _ _ _ _ := ordered (sorted u pos) _ _
  inner p := by
    rw [← u.mem,List.mem_iff_getElem]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i+1,by omega,by omega,by simp [List.getElem_append_left hi]⟩
    rintro ⟨_|i,hi,v,rfl⟩
    · omega
    have b : i < l.length := by omega
    exact ⟨i,b,by simp [List.getElem_append_left b]⟩

end Scale
end WeakUnits.Cutting
