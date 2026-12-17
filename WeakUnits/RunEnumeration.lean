module
public import WeakUnits.PositiveCancellation

@[expose] public section

/-! # Enumerating selected vertices of an ordinal without repetitions -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

namespace Runs
variable {l : Nat} {f : Arrow m n} {r : Arrow k n} {u : Arrow m k}

def Occurs (f : Arrow m n) (a : Nat) := ∃ i, ∃ hi : i ≤ m, f.atV i hi = a

theorem occurs (f : Arrow m n) (i hi) : Occurs f (f.atV i hi) := ⟨i,hi,rfl⟩

theorem bounds {a} (h : Occurs f a) : f.first ≤ a ∧ a ≤ f.last := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨f.low _ _,f.high _ _⟩

theorem skips (f : Arrow m n) (i : Fin m) {a : Nat}
    (l : f.atV i.val (Nat.le_of_lt i.isLt) < a) (b : a < f.atV (i.val+1) i.isLt) :
    ¬ Occurs f a := by
  rintro ⟨j,hj,rfl⟩
  rcases Nat.lt_or_ge i.val j with h|h
  · exact Nat.not_lt_of_ge (f.mono _ _ _ _ h) b
  exact Nat.not_lt_of_ge (f.mono _ _ _ _ h) l

theorem enumerate (n : Nat) (P : Nat → Prop) (ne : ∃ i, P i) (b : ∀ i, P i → i ≤ n) :
    ∃ k, ∃ p : Arrow k n, Increasing p ∧ ∀ i, Occurs p i ↔ P i := by
  classical
  let a := (List.range (n+1)).filter (fun i => decide (P i))
  have mem (i : Nat) : i ∈ a ↔ P i := by
    simp only [a,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (b i h),h⟩⟩
  obtain ⟨i,h⟩ := ne
  have lt := List.length_pos_of_mem ((mem i).mpr h)
  have idx (j) (w : j ≤ a.length - 1) : j < a.length := by omega
  have ord : a.Pairwise (fun i j => i < j) := List.Pairwise.filter _ List.pairwise_lt_range
  have rise := List.pairwise_iff_getElem.mp ord
  let p : Arrow (a.length - 1) n :=
    ⟨fun i hi => a[i]'(idx i hi),fun i hi => b _ ((mem _).mp (List.getElem_mem (idx i hi))),
      fun i j hi hj q => by
        rcases Nat.eq_or_lt_of_le q with rfl|e
        · exact Nat.le_refl _
        exact Nat.le_of_lt (rise i j _ _ e)⟩
  refine ⟨_,p,fun i j hi hj q => rise i j _ _ q,?_⟩
  intro j
  rw [← mem,List.mem_iff_getElem]
  exact ⟨fun ⟨i,u,v⟩ => ⟨i,idx _ u,v⟩,fun ⟨i,u,v⟩ => ⟨i,by omega,v⟩⟩

theorem along (p : Increasing r) (a : ∀ i, Occurs f i → Occurs r i) :
    ∃ u : Arrow m k, u.comp r = f := by
  have pre (i hi) := a _ (occurs f i hi)
  let w (i hi) := (pre i hi).choose
  have b (i hi) : w i hi ≤ k := (pre _ _).choose_spec.choose
  have e (i hi) : r.atV (w i hi) (b i hi) = f.atV i hi := (pre _ _).choose_spec.choose_spec
  have mono (i j hi hj) (l : i ≤ j) : w i hi ≤ w j hj := by
    apply Nat.le_of_not_gt
    intro s
    have a := p _ _ (b j hj) (b i hi) s
    rw [e,e] at a
    exact Nat.not_lt_of_ge (f.mono _ _ hi hj l) a
  exact ⟨⟨w,b,mono⟩,Arrow.ext e⟩

end Runs
end Positive
end WeakUnits.Theta
