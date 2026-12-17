module
public import WeakUnits.IntervalCuts
public import WeakUnits.FramedFactors

@[expose] public section

/-! # Computing the event mask at each vertex of a labelled ordinal -/
namespace WeakUnits.Interval
open Words Cutting Orders Factorizations
variable {C G E : Type} {M : Model G C} {K : Book M} {A : Category C}
  {n : Nat} {a : C} {p : Chain A n} {F : Flags (K.R a)}

theorem align_le {s t : ∀ i, i ≤ n → E} (r : E → Nat)
    (u : ∀ i j hi hj, i < j → r (s i hi) < r (s j hj))
    (v : ∀ i j hi hj, i < j → r (t i hi) < r (t j hj))
    (w : ∀ i hi, ∃ j, ∃ hj, t j hj = s i hi) :
    ∀ i j hi hj, s i hi = t j hj → i ≤ j := by
  intro i
  induction i with
  | zero => exact fun _ _ _ _ => Nat.zero_le _
  | succ i ih =>
    intro j hi hj e
    have l : i ≤ n := by omega
    obtain ⟨k,hk,y⟩ := w i l
    have z := ih k l hk y.symm
    have x := u i (i+1) l hi (Nat.lt_succ_self _)
    rw [← y,e] at x
    rcases Nat.lt_trichotomy j k with h|h|h
    · exact False.elim (Nat.lt_asymm x (v j k hj hk h))
    · subst k; exact False.elim (Nat.lt_irrefl _ x)
    omega

theorem align {s t : ∀ i, i ≤ n → E} (r : E → Nat)
    (u : ∀ i j hi hj, i < j → r (s i hi) < r (s j hj))
    (v : ∀ i j hi hj, i < j → r (t i hi) < r (t j hj))
    (w : ∀ e, (∃ i, ∃ hi, s i hi = e) ↔ ∃ i, ∃ hi, t i hi = e) :
    ∀ i hi, s i hi = t i hi := by
  have f := fun i hi => (w _).mp ⟨i,hi,rfl⟩
  have g := fun i hi => (w _).mpr ⟨i,hi,rfl⟩
  intro i hi
  obtain ⟨j,hj,e⟩ := f i hi
  obtain rfl := Nat.le_antisymm (align_le r u v f i j hi hj e.symm) (align_le r v u g j i hj hi e)
  exact e.symm

namespace Chain
variable (H : Attached K A)

theorem endpoints (h : p.total = a) :
    (split H h 0 (Nat.zero_le _)).mark = zero ∧
    (split H h n (Nat.le_refl _)).mark = Cutting.total (fun _ => True) := by
  constructor
  · funext x
    apply Bool.eq_false_iff.mpr
    intro e
    have v := List.length_pos_of_mem (List.mem_filter.mpr ⟨(K.D a).all x,e⟩)
    rw [split_rank,(H.zero _).mpr (p.idle 0 _)] at v
    contradiction
  have r := split_rank H h n (Nat.le_refl _)
  have t : ((K.D a).base.filter (split H h n (Nat.le_refl _)).mark) = (K.D a).base := by
    apply List.filter_sublist.eq_of_length_le
    rw [size K.top (K.D a),r]
    exact Nat.le_of_eq (congrArg K.top.count h.symm)
  funext x
  exact (List.filter_eq_self.mp t x ((K.D a).all x)).trans (total_iff.mpr trivial).symm

theorem strict (h : p.total = a) (pos : p.Positive) (i j hi hj) (lt : i < j) :
    ((K.D a).base.filter (split H h i hi).mark).length <
      ((K.D a).base.filter (split H h j hj).mark).length := by
  rw [split_rank,split_rank,weight K.top
    (H.graph.mpr (p.join 0 i j (Nat.zero_le _) (Nat.le_of_lt lt) hj))]
  exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero fun t => positive_part pos lt hj H ((H.zero _).mp t))

theorem computed (h : p.total = a) (pos : p.Positive) (g : Records K.top (K.D a) p.edges F)
    (z : Scale F n) :
    ∀ i hi, (split H h i hi).mark = z.cut i hi := by
  apply align (fun f => ((K.D a).base.filter f).length) (strict H h pos)
  · intro i j hi hj lt
    exact strict_index _ ⟨(z.order _ _ hi hj).mpr (Nat.le_of_lt lt),
      fun e => Nat.ne_of_lt lt (z.inj e)⟩ (K.D a).all
  intro e
  rw [z.occurs,marks H h g]
  obtain ⟨u,v⟩ := endpoints H h
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases f : i = 0
    · subst i; exact .inl u
    by_cases d : i = n
    · subst i; exact .inr (.inl v)
    exact .inr (.inr ⟨i,by omega,by omega,rfl⟩)
  rintro (rfl|rfl|⟨i,hi,_,rfl⟩)
  · exact ⟨_,_,u⟩
  · exact ⟨_,_,v⟩
  exact ⟨_,_,rfl⟩

end Chain
end WeakUnits.Interval
