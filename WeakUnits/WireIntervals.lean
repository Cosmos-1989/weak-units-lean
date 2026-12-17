module
public import WeakUnits.PlaneOrder

@[expose] public section

/-!
# Recognizing a consecutive subword by its occupied gaps

The leftmost gap of each wire fixes its position and width. A wire
tracked through an unchanging portion of a history keeps this coordinate,
even if the number of earlier wires changes.
-/
namespace WeakUnits.Rewriting.Line
variable {E : Type} {u v w x y z : Line E} {i j k : Nat} {a : Wire E}

def Contains (x : Line E) (i : Nat) (w : Line E) : Prop :=
  ∃ u v, mass u = i ∧ x = u ++ w ++ v

def At (x : Line E) (i : Nat) (a : Wire E) : Prop := Contains x i [a]

theorem at_iff : At x i a ↔ ∃ u v, mass u = i ∧ x = u ++ a::v := by
  simp [At,Contains]

theorem at_bound (h : At x i a) : i < mass x := by
  obtain ⟨l,r,rfl,rfl⟩ := at_iff.mp h
  rw [mass_append,mass_cons]
  have := a.pos
  omega

theorem at_append : At (x ++ y) i a ↔ At x i a ∨ ∃ j, i = mass x + j ∧ At y j a := by
  constructor
  · intro h
    obtain ⟨l,r,rfl,e⟩ := at_iff.mp h
    rcases List.append_eq_append_iff.mp e with ⟨m,rfl,_⟩|⟨m,rfl,middle⟩
    · right
      rw [mass_append]
      exact ⟨mass m,rfl,at_iff.mpr ⟨m,r,rfl,by assumption⟩⟩
    · cases m with
      | nil =>
        right
        simp only [List.nil_append,List.append_nil] at *
        exact ⟨0,rfl,at_iff.mpr ⟨[],r,rfl,by simp_all⟩⟩
      | cons b m =>
        left
        obtain ⟨rfl,_⟩ := List.cons.inj middle
        exact at_iff.mpr ⟨l,m,rfl,rfl⟩
  · rintro (h|⟨j,rfl,h⟩)
    · obtain ⟨l,r,rfl,rfl⟩ := at_iff.mp h
      exact at_iff.mpr ⟨l,r ++ y,rfl,by simp⟩
    obtain ⟨l,r,rfl,rfl⟩ := at_iff.mp h
    exact at_iff.mpr ⟨x ++ l,r,mass_append _ _,by simp⟩

theorem at_first (lt : i < mass x) : At (x ++ y) i a ↔ At x i a := by
  rw [at_append]
  exact or_iff_left (by rintro ⟨_,e,_⟩; omega)

theorem at_rest (le : mass x ≤ i) : At (x ++ y) i a ↔ At y (i - mass x) a := by
  rw [at_append]
  constructor
  · rintro (h|⟨j,rfl,h⟩)
    · exact False.elim (Nat.not_lt_of_ge le (at_bound h))
    simpa using h
  exact fun h => .inr ⟨_,(Nat.add_sub_of_le le).symm,h⟩

theorem at_middle (lo : mass u ≤ i) (hi : i < mass u + mass v) :
    At (u ++ v ++ w) i a ↔ At v (i - mass u) a := by
  rw [at_first (by rwa [mass_append]),at_rest lo]

theorem join (f : Contains x i u) (g : Contains x (i + mass u) v) :
    Contains x i (u ++ v) := by
  obtain ⟨p,q,rfl,rfl⟩ := f
  obtain ⟨p',q',e,h⟩ := g
  rw [List.append_assoc p' v q'] at h
  obtain ⟨rfl,rfl⟩ := split_eq h ((mass_append _ _).trans e.symm)
  exact ⟨p,q',rfl,by simp⟩

theorem contains_of_wires (ne : w ≠ [])
    (seen : ∀ j b, At w j b → At x (i+j) b) : Contains x i w := by
  induction w generalizing i with
  | nil => contradiction
  | cons b l ih =>
    have head : At x i b := seen 0 b (at_iff.mpr ⟨[],l,rfl,rfl⟩)
    by_cases h : l = []
    · subst l; exact head
    apply join (u := [b]) head
    apply ih h
    intro j a t
    have r : At ([b] ++ l) (mass [b] + j) a := at_append.mpr (.inr ⟨_,rfl,t⟩)
    rw [Nat.add_assoc]
    exact seen _ _ r

theorem eq_of_decoration {L R : List E} (e : read x = L ++ read y ++ R)
    (u : Line E) (hu : read u = L) (prefixEq : ∃ t, x = u ++ t) (known : Contains x (mass u) y) :
    ∃ v, read v = R ∧ x = u ++ y ++ v := by
  obtain ⟨v,rfl⟩ := prefixEq
  obtain ⟨l,r,k,h⟩ := known
  rw [List.append_assoc] at h
  obtain ⟨rfl,rfl⟩ := split_eq h k.symm
  refine ⟨r,?_,by simp⟩
  simpa [hu] using e

end WeakUnits.Rewriting.Line
