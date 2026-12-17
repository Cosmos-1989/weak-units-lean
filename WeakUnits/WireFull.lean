module
public import WeakUnits.WireLocality

@[expose] public section

/-! # Fullness as absence of an unused input wire -/
namespace WeakUnits.Rewriting
open Line
variable {P : Rules} {E : Type} {d : E → Tile P} {p : List E}
    {l : History P} {x y : Line P.Edge} {i j k g : Nat}
    {b : Tile P} {s : Step P}

theorem through_unique (h : Through x g i) (k : Through x g j) : i = j := by
  obtain ⟨l,a,r,rfl,rfl,lo,hi⟩ := h
  obtain ⟨u,c,v,e,rfl,m,n⟩ := k
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,p⟩|⟨t,rfl,p⟩
  · cases t with
    | nil => simp
    | cons w t =>
      obtain ⟨rfl,_⟩ := List.cons.inj p
      rw [mass_append,mass_cons] at m
      omega
  · cases t with
    | nil => simp
    | cons w t =>
      obtain ⟨rfl,_⟩ := List.cons.inj p
      rw [mass_append,mass_cons] at lo
      omega

theorem Step.bypass_det (a : s.bypass i j) (e : s.bypass i k) : j = k := by
  unfold bypass at *
  rcases a with ha | ⟨_,_,_⟩ <;> rcases e with hk | ⟨_,_,_⟩ <;> omega

theorem Draw.missed (h : Draw b x s y) (m : ¬ b.covers g) (t : Through x g i) :
    ∃ j, s.bypass i j ∧ Through y g j := by
  have bd := (through_bound t).2
  obtain ⟨u,v,e,rfl,rfl,rfl⟩ := h.unpack
  unfold Tile.covers Tile.right at m
  by_cases p : g < mass u
  · obtain ⟨k,a⟩ := through_exists p
    have l := through_front (through_front a b.lower) v
    obtain rfl := through_unique t l
    exact ⟨_,.inl ⟨by simpa using (through_bound a).1,rfl⟩,through_front (through_front a b.upper) v⟩
  · have lo : mass (u ++ b.lower) ≤ g := by rw [mass_append]; omega
    rw [mass_append (u ++ b.lower)] at bd
    obtain ⟨k,a⟩ := through_exists (x := v) (g := g - mass (u ++ b.lower)) (by omega)
    have t' := through_back a (u ++ b.lower)
    rw [Nat.add_sub_of_le lo] at t'
    obtain rfl := through_unique t t'
    have t'' := through_back a (u ++ b.upper)
    rw [show mass (u ++ b.upper) = mass (u ++ b.lower) by simp [b.balance],Nat.add_sub_of_le lo] at t''
    exact ⟨_,.inr ⟨k,by simp [← b.src],by simp [← b.dst]⟩,t''⟩

theorem Draw.crossed (h : Draw b x s y) (m : b.covers g) (t : Through x g i) :
    ¬ s.bypass i j := by
  obtain ⟨u,v,e,rfl,rfl,rfl⟩ := h.unpack
  unfold Tile.covers Tile.right at m
  obtain ⟨k,a⟩ := through_exists (x := b.lower) (g := g - mass u) (by omega)
  have l := through_front (through_back a u) v
  rw [Nat.add_sub_of_le (by omega)] at l
  have lt := (through_bound a).1
  obtain rfl := through_unique t l
  simp only [Step.bypass,read_length,← b.src]
  rintro (h|⟨_,_,_⟩) <;> omega

theorem Plot.missed_iff (h : Plot d x p l y) (t : Through x g i) :
    ¬ Hit d p g ↔ ∃ j, Unused l i j := by
  induction h generalizing i with
  | nil => exact ⟨fun _ => ⟨_,.nil _⟩,by simp [Hit]⟩
  | @cons _ _ _ a _ _ p u _ ih =>
    have iff : Hit d (a::p) g ↔ (d a).covers g ∨ Hit d p g := by simp [Hit]
    rw [iff,not_or]
    constructor
    · rintro ⟨no,rest⟩
      obtain ⟨j,b,q⟩ := u.missed no t
      obtain ⟨k,v⟩ := (ih q).mp rest
      exact ⟨k,.cons b v⟩
    · rintro ⟨k,h⟩
      cases h with
      | cons b v =>
        have no : ¬ (d a).covers g := fun m => u.crossed m t b
        obtain ⟨j,b',q⟩ := u.missed no t
        obtain rfl := Step.bypass_det b b'
        exact ⟨no,(ih q).mpr ⟨k,v⟩⟩

theorem Plot.full (h : Plot d x p l y) (f : Full (read x) l) (k : g < mass x) : Hit d p g := by
  obtain ⟨i,t⟩ := through_exists k
  apply Classical.byContradiction
  intro e
  obtain ⟨j,a⟩ := (h.missed_iff t).mp e
  exact f.2 i (by simpa using (through_bound t).1) j a

theorem through_index (h : i < x.length) : ∃ g, Through x g i := by
  induction x generalizing i with
  | nil => contradiction
  | cons a x ih =>
    cases i with
    | zero => exact ⟨0,[],a,x,rfl,rfl,Nat.le_refl _,by simpa using a.pos⟩
    | succ i =>
      obtain ⟨g,t⟩ := ih (Nat.lt_of_succ_lt_succ h)
      have q := through_back t [a]
      rw [List.length_singleton,Nat.add_comm 1] at q
      exact ⟨_,q⟩

theorem Plot.full_iff (h : Plot d x p l y) :
    Full (read x) l ↔ l ≠ [] ∧ ∀ g, g < mass x → Hit d p g := by
  refine ⟨fun f => ⟨f.1,fun _ => h.full f⟩,?_⟩
  rintro ⟨ne,full⟩
  refine ⟨ne,?_⟩
  intro i m j u
  rw [read_length] at m
  obtain ⟨g,t⟩ := through_index m
  exact (h.missed_iff t).mpr ⟨j,u⟩ (full g (through_bound t).2)

theorem full_exchange {x y : Word P} {k : History P}
    (h : Run x l y) (e : Exchange l k) : Full x l ↔ Full x k := by
  by_cases empty : l = []
  · subst l
    have eq := List.length_eq_zero_iff.mp e.length.symm
    rw [eq]
  obtain ⟨C⟩ := coordinates h
  obtain ⟨q,g,r⟩ := C.plotted.move e
  have u : read C.input = x := by
    have t := C.plotted.run
    cases l with
    | nil => contradiction
    | cons a l => exact (Run.cons_iff.mp t).1.trans (Run.cons_iff.mp h).1.symm
  rw [← u,C.plotted.full_iff,g.full_iff]
  have ne : k ≠ [] := fun t => empty (List.length_eq_zero_iff.mp (e.length.trans (by rw [t]; rfl)))
  rw [and_iff_right empty,and_iff_right ne]
  simp only [hit_iff,slices r]

end WeakUnits.Rewriting
