module
public import WeakUnits.ColumnOrder

@[expose] public section

/-! # Finite horizontal bases with possibly empty columns -/
namespace WeakUnits.Interval.Column
open Theta Pasting Join
variable {C : Type} {A : Category C} {a : C} {p q : Column A a} (L : Length A)

theorem Refines.coordinates (e : Refines p q) (i hi) :
    p.atCut L i hi = q.atCut L _ (e.map.bound i hi) := by
  unfold atCut
  rw [← e.value,Length.first e.active]

theorem Refines.incl (e : Refines p q) (x : Nat) (m : p.Marks L x) : q.Marks L x := by
  obtain ⟨i,hi,rfl⟩ := m
  exact ⟨_,_,(e.coordinates L i hi).symm⟩

theorem of_marks (u : L.Rigid) (h : ∀ x, p.Marks L x → q.Marks L x) : p.Refines q := by
  have w (i hi) := h _ ⟨i,hi,rfl⟩
  let f := fun i hi => (w i hi).choose
  have b (i hi) : f i hi ≤ q.n := (w i hi).choose_spec.choose
  have v (i hi) : q.atCut L (f i hi) (b i hi) = p.atCut L i hi :=
    (w i hi).choose_spec.choose_spec
  let g : Arrow p.n q.n := {
    atV := f
    bound := b
    mono i j hi hj le := (q.mono L _ _).mp (by
      rw [v,v]; exact (p.mono L _ _).mpr le) }
  have t : Support.Ordinal.Active g :=
    ⟨L.position q.pos (b 0 _) (Nat.zero_le _)
      ((v _ _).trans ((p.start L).trans (q.start L).symm)),
      L.position q.pos (b p.n _) (Nat.le_refl _)
        ((v _ _).trans ((p.stop L).trans (q.stop L).symm))⟩
  refine ⟨g,t,?_⟩
  have z := ((q.path.res_active t).trans q.total).trans p.total.symm
  apply Chain.eq_edge _ (congrArg A.src z)
  apply fun i => L.recover u z ?_ i (Nat.zero_le _) i.isLt
  intro j _ _
  have pref (i hi) :
      L.rank ((q.path.res g).part 0 i (Nat.zero_le _) hi) = p.atCut L i hi := by
    rw [Length.first t]
    exact v i hi
  have eq := L.add ((q.path.res g).join 0 j.val (j.val+1) (Nat.zero_le _) (Nat.le_succ _) j.isLt)
  rw [pref,pref,p.gap L j] at eq
  exact (Nat.add_left_cancel eq).symm

theorem finite (u : L.Rigid) (a : C) : FiniteOrder (bases A a) := by
  have b : Listed (Fin (L.rank a+1)) := ⟨_,List.mem_finRange⟩
  refine ⟨fun _ _ h k => Refines.antisymm h k,
    b.subsets.embed (fun p : Column A a => fun i => p.Marks L i.val) ?_⟩
  have r {p q : Column A a} (h : ∀ x : Fin (L.rank a+1), p.Marks L x.val = q.Marks L x.val) :
      p.Refines q := by
    apply of_marks L u
    rintro x ⟨i,hi,rfl⟩
    exact (h ⟨_,Nat.lt_succ_of_le (p.ceiling L i hi)⟩).mp ⟨_,_,rfl⟩
  exact fun _ _ e => (r (congrFun e)).antisymm (r (congrFun e.symm))

theorem between (p : Column A a) (k : Nat) (b : k ≤ L.rank a) (m : ¬ p.Marks L k) :
    ∃ i : Fin p.n, p.atCut L i.val (Nat.le_of_lt i.isLt) < k ∧
      k < p.atCut L (i.val+1) i.isLt := by
  have t : k < p.atCut L p.n (Nat.le_refl _) := by
    rw [p.stop L]
    exact Nat.lt_of_le_of_ne b (fun e => m (e.symm ▸ p.last L))
  suffices ∀ n, ∀ hn : n ≤ p.n, k < p.atCut L n hn →
      ∃ i : Fin p.n, p.atCut L i.val (Nat.le_of_lt i.isLt) < k ∧
        k < p.atCut L (i.val+1) i.isLt from this _ _ t
  intro n
  induction n with
  | zero =>
    intro _ t
    rw [p.start L] at t
    omega
  | succ i ih =>
    intro hi t
    rcases Nat.lt_trichotomy (p.atCut L i (Nat.le_of_lt hi)) k with h|h|h
    · exact ⟨⟨i,hi⟩,h,t⟩
    · exact (m ⟨_,_,h⟩).elim
    exact ih _ h

end WeakUnits.Interval.Column
