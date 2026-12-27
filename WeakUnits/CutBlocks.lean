module
public import WeakUnits.RankedPartitions

@[expose] public section

/-! # Recover every ordered block as the difference between successive cuts -/

namespace WeakUnits.Cutting
open Join Orders CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop} {n m l : Nat}

namespace Scale
variable {F : Levels R P} (D : Scale F n)

def enters (x : E) (j : Fin n) : Prop :=
  D.cut j.val (Nat.le_of_lt j.isLt) x = false ∧ D.cut (j.val+1) j.isLt x = true

theorem before (x : E) (i : Nat) (hi : i ≤ n) (e : D.cut i hi x = true) :
    ∃ j, D.enters x j := by
  induction i with
  | zero =>
    rw [D.first] at e
    exact False.elim (Bool.false_ne_true e)
  | succ i ih =>
    have k : i ≤ n := Nat.le_of_succ_le hi
    cases h : D.cut i k x with
    | false => exact ⟨⟨i,hi⟩,h,e⟩
    | true => exact ih k h

theorem enters_iff {j : Fin n} {x : E} (w : D.enters x j) (i : Nat) (hi : i ≤ n) :
    D.cut i hi x = true ↔ j.val < i := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro l
    have v := (D.order i j.val hi (Nat.le_of_lt j.isLt)).mpr l x h
    exact Bool.false_ne_true (w.1.symm.trans v)
  exact fun h => (D.order (j.val+1) i j.isLt hi).mpr h x w.2

theorem populated (j : Fin n) : ∃ x : Subtype P, D.enters x.val j := by
  apply Classical.byContradiction
  intro h
  have v : Included (D.cut (j.val+1) j.isLt) (D.cut j.val (Nat.le_of_lt j.isLt)) := by
    intro x e
    cases t : D.cut j.val (Nat.le_of_lt j.isLt) x with
    | true => rfl
    | false => exact False.elim (h ⟨⟨x,D.bound _ _ x e⟩,t,e⟩)
  exact Nat.not_succ_le_self _ ((D.order _ _ _ _).mp v)

theorem reached (x : Subtype P) : ∃ j, D.enters x.val j :=
  D.before x.val n (Nat.le_refl _) (by rw [D.last]; exact total_iff.mpr x.property)

def rank (x : Subtype P) : Fin n := (D.reached x).choose

theorem rank_spec (x : Subtype P) (i : Nat) (hi : i ≤ n) :
    D.cut i hi x.val = true ↔ (D.rank x).val < i :=
  D.enters_iff (D.reached x).choose_spec i hi

theorem rank_onto : Function.Surjective D.rank := by
  intro j
  obtain ⟨x,h⟩ := D.populated j
  have u := (D.rank_spec x _ j.isLt).mp h.2
  have v : ¬ (D.rank x).val < j.val := fun l =>
    Bool.false_ne_true (h.1.symm.trans ((D.rank_spec x _ (Nat.le_of_lt j.isLt)).mpr l))
  exact ⟨x,Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ u) (Nat.le_of_not_lt v))⟩

theorem downward (i : Nat) (hi : i ≤ n) (x y : Subtype P) (r : R x.val y.val)
    (e : D.cut i hi y.val = true) : D.cut i hi x.val = true := by
  rcases (D.occurs _).mp ⟨i,hi,rfl⟩ with h|h|h
  · rw [h] at e
    exact False.elim (Bool.false_ne_true e)
  · rw [h]
    exact total_iff.mpr x.property
  exact F.ideal h _ _ x.property r e

def partition : Ranked R P where
  size := n
  block := D.rank
  onto := D.rank_onto
  ordered x y r := Nat.le_of_lt_succ ((D.rank_spec x ((D.rank y).val+1) (D.rank y).isLt).mp
    (D.downward _ _ x y r (D.reached y).choose_spec.2))

theorem read_back (i : Nat) (hi : i ≤ n) : D.partition.initial i = D.cut i hi := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [Ranked.mem]
  exact ⟨fun ⟨h,l⟩ => (D.rank_spec ⟨x,h⟩ i hi).mpr l,
    fun l => ⟨D.bound i hi x l,(D.rank_spec ⟨x,D.bound i hi x l⟩ i hi).mp l⟩⟩

theorem recovers : D.partition.cuts = F := by
  apply Levels.ext
  intro p
  rw [D.inner]
  constructor
  · rintro ⟨i,h,t,rfl⟩
    exact ⟨i,h,t,(D.read_back i (Nat.le_of_lt h)).symm⟩
  rintro ⟨i,h,t,rfl⟩
  exact ⟨i,h,t,D.read_back i (Nat.le_of_lt h)⟩

theorem partition_exists (h : Listed E) (F : Levels R P) : ∃ A : Ranked R P, A.cuts = F := by
  by_cases e : ∃ x, P x
  · obtain ⟨l,t⟩ := enumerate h F
    exact ⟨_,(ofLists t e).recovers⟩
  exact ⟨_,(nil F (fun x hx => e ⟨x,hx⟩)).recovers⟩

end Scale
end
end WeakUnits.Cutting
