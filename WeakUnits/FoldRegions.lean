module
public import WeakUnits.FoldIntervals

@[expose] public section

/-! # Event supports along an interval of lower composites -/
namespace WeakUnits.Interval
open Cutting Words Pasting Theta
variable {C G J : Type} {M : Model G C} {K : Book M} {A : Category C}
    {n m : Nat} {b : J → C}

structure Lower (K : Book M) (A : Category C) : Prop where
  empty : ∀ o, K.top.count (A.unit o) = 0
  pair : ∀ x y, A.dst x = A.src y → Nonempty (K.Pairing A.mul x y)

namespace Lower
variable (L : Lower K A) (p : Chain A n)
    {P : Fin n → J → Prop} {v : Fin n → (J → C) → C}

include L
theorem interval (reg : ∀ k, K.Regions (p.edge k) b (P k) (v k))
    (disjoint : ∀ k l j, P k j → P l j → k = l)
    (i j a t) : Nonempty (K.Regions (p.part i j a t) b
      (fun w => ∃ k : Fin n, i ≤ k.val ∧ k.val < j ∧ P k w)
      (fun s => p.eval i j a t (fun k => v k s))) := by
  induction a with
  | refl =>
    have z : (fun w => ∃ k : Fin n, i ≤ k.val ∧ k.val < i ∧ P k w) = fun _ => False :=
      funext fun _ => propext ⟨fun ⟨_,u,t,_⟩ => Nat.not_lt_of_ge u t,False.elim⟩
    simp only [z,Chain.vertices,Chain.eval_nil]
    exact ⟨Book.Regions.none _ (L.empty _)⟩
  | @step j a ih =>
    obtain ⟨r⟩ := ih (Nat.le_of_lt t)
    have f := p.join _ j (j+1) a (Nat.le_succ _) t
    obtain ⟨w⟩ := L.pair _ _ f.1
    let k : Fin n := ⟨j,t⟩
    have d (x : J) : (∃ u : Fin n, i ≤ u.val ∧ u.val < j ∧ P u x) → P k x → False := by
      rintro ⟨u,_,h,y⟩ e
      have eq := disjoint u k x y e
      subst u
      exact Nat.lt_irrefl _ h
    have u : (fun z => ∃ l : Fin n, i ≤ l.val ∧ l.val < j.succ ∧ P l z) =
        fun z => (∃ l : Fin n, i ≤ l.val ∧ l.val < j ∧ P l z) ∨ P k z := by
      funext z
      apply propext
      constructor
      · rintro ⟨l,m,g,h⟩
        by_cases e : l.val = j
        · obtain rfl := show l = k from Fin.ext e
          exact .inr h
        exact .inl ⟨l,m,by omega,h⟩
      rintro (⟨l,m,g,h⟩|e)
      · exact ⟨l,m,Nat.lt_succ_of_lt g,h⟩
      exact ⟨k,a,Nat.lt_succ_self _,e⟩
    rw [u,← f.2]
    simp only [Chain.eval_step p i j a t]
    exact ⟨r.add (reg k) w d⟩

theorem factors (reg : ∀ k, K.Regions (p.edge k) b (P k) (v k))
    (disjoint : ∀ k l j, P k j → P l j → k = l) (covers : ∀ j, ∃ k, P k j) :
    Nonempty (K.Regions p.total b (fun _ => True)
      (fun s => p.all (fun k => v k s))) := by
  have u : (fun _ : J => True) =
      fun w => ∃ k : Fin n, 0 ≤ k.val ∧ k.val < n ∧ P k w := by
    funext w
    obtain ⟨k,h⟩ := covers w
    exact propext ⟨fun _ => ⟨k,Nat.zero_le _,k.isLt,h⟩,fun _ => trivial⟩
  rw [u]
  exact L.interval p reg disjoint _ _ _ _

theorem lower_part (i j a t) : Nonempty (K.Regions (p.part i j a t) p.edge
    (fun k => i ≤ k.val ∧ k.val < j) (p.eval i j a t)) := by
  have h := L.interval p (P := fun l k => k = l) (v := fun k s => s k)
    (fun k => Book.Regions.one K p.edge k)
    (fun _ _ _ d e => d.symm.trans e) i j a t
  simpa only [exists_eq_right_right',and_assoc] using h

theorem lower_all : Nonempty (K.Regions p.total p.edge (fun _ => True) p.all) :=
  L.factors p (P := fun l k => k = l) (v := fun k s => s k)
    (fun k => Book.Regions.one K p.edge k)
    (fun _ _ _ d e => d.symm.trans e) (fun j => ⟨j,rfl⟩)

theorem lower_res (f : Arrow m n) (i : Fin m) :
    Nonempty (K.Regions ((p.res f).edge i) p.edge (Cross f i) (p.portion f i)) :=
  L.lower_part p _ _ _ _

end Lower
end WeakUnits.Interval
