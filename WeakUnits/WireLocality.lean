module
public import WeakUnits.WireIntervals

@[expose] public section

/-!
# Locality of a full block

An unchanged wire keeps its absolute coordinate. At the first change
of a given gap, its incoming wire is determined by the tile. Thus every
way of performing a full block begins with exactly the prescribed
consecutive input word, independently of all changes outside the block.
-/
namespace WeakUnits.Rewriting
open Line

variable {P : Rules} {E : Type} {d : E → Tile P} {p q : List E}
    {l k : History P} {x y z x' y' : Line P.Edge} {i : Nat} {a : Wire P.Edge}
    {b : Tile P} {s t : Step P}

theorem Draw.first_hit (f : Draw b x s y) (g : Draw b x' t y') (h : b.covers i) :
    At x i a ↔ At x' i a := by
  obtain ⟨u,v,r,rfl,_,_⟩ := f.unpack
  obtain ⟨u',v',r',rfl,_,_⟩ := g.unpack
  obtain ⟨l,h⟩ := h
  unfold Tile.right at h
  rw [at_middle (by omega) (by omega),at_middle (u := u') (v := b.lower) (by omega) (by omega),
    r,r']

theorem Draw.quiet (f : Draw b x s y) (h : ¬ b.covers i) : At x i a ↔ At y i a := by
  obtain ⟨u,v,r,rfl,rfl,_⟩ := f.unpack
  unfold Tile.covers Tile.right at h
  by_cases first : i < mass u
  · rw [List.append_assoc,List.append_assoc,at_first first,at_first first]
  rw [at_rest (x := u ++ b.lower) (by rw [mass_append]; omega),
    at_rest (x := u ++ b.upper) (by rw [mass_append,← b.balance]; omega),
    mass_append,mass_append,b.balance]

def Hit (d : E → Tile P) (p : List E) (i : Nat) : Prop := ∃ e ∈ p, (d e).covers i

theorem hit_iff : Hit d p i ↔ slice d p i ≠ [] := by
  constructor
  · rintro ⟨a,k,h⟩
    exact List.ne_nil_of_mem (slice_mem.mpr ⟨k,h⟩)
  intro h
  obtain ⟨a,w⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨a,slice_mem.mp w⟩

theorem Plot.first_hit (h : Plot d x p l y) (g : Plot d x' p k y') (hit : Hit d p i) :
    At x i a ↔ At x' i a := by
  induction h generalizing x' k with
  | nil => simp [Hit] at hit
  | @cons _ _ _ e _ _ _ f _ ih =>
    cases g with
    | cons f' h' =>
      by_cases m : (d e).covers i
      · exact f.first_hit f' m
      rw [f.quiet m,f'.quiet m]
      apply ih h'
      obtain ⟨b,z,u⟩ := hit
      exact ⟨b,(List.mem_cons.mp z).resolve_left (by rintro rfl; contradiction),u⟩

theorem Plot.recognize (h : Plot d x p l y) (g : Plot d x' p k y')
    {u : Line P.Edge} {j : Nat} (w : Contains x j u) (ne : u ≠ [])
    (full : ∀ i, j ≤ i → i < j + mass u → Hit d p i) : Contains x' j u := by
  obtain ⟨l,r,rfl,rfl⟩ := w
  apply contains_of_wires ne
  intro i a t
  have k := Nat.add_lt_add_left (at_bound t) (mass l)
  rw [← h.first_hit g (full _ (Nat.le_add_right _ _) k),at_middle (Nat.le_add_right _ _) k]
  simpa using t

/-- A step can leave a wire alone either before or after the input
subword. In the latter case its list position can change. -/
def Step.bypass (s : Step P) (i j : Nat) : Prop :=
  (i < s.left.length ∧ j = i) ∨
  ∃ k, i = s.left.length + (P.input s.rule).length + k ∧
       j = s.left.length + (P.output s.rule).length + k

inductive Unused : History P → Nat → Nat → Prop where
  | nil (n : Nat) : Unused ([] : History P) n n
  | cons {l : History P} {s : Step P} {i j k : Nat} :
      s.bypass i j → Unused l j k → Unused (s::l) i k

def Full (x : Word P) (l : History P) : Prop :=
  l ≠ [] ∧ ∀ i, i < x.length → ∀ j, ¬ Unused l i j

/-- The wire at a gap can be addressed both by word position and by
the interval of gaps it occupies. -/
def Through (x : Line P.Edge) (g i : Nat) : Prop :=
  ∃ u a v, x = u ++ a::v ∧ i = u.length ∧ mass u ≤ g ∧ g < mass u + a.width

theorem through_bound {g i} (h : Through x g i) : i < x.length ∧ g < mass x := by
  obtain ⟨u,a,v,rfl,rfl,r,t⟩ := h
  rw [mass_append,mass_cons,List.length_append,List.length_cons]
  omega

theorem through_exists {g} (h : g < mass x) : ∃ i, Through x g i := by
  induction x generalizing g with
  | nil => contradiction
  | cons a t ih =>
    by_cases b : g < a.width
    · exact ⟨0,[],a,t,rfl,rfl,Nat.zero_le _,by simpa using b⟩
    rw [mass_cons] at h
    obtain ⟨i,u,z,v,rfl,rfl,j,k⟩ := ih (g := g - a.width) (by omega)
    exact ⟨(a::u).length,a::u,z,v,rfl,rfl,by rw [mass_cons]; omega,by rw [mass_cons]; omega⟩

theorem through_front {g j} (h : Through x g j) (y : Line P.Edge) : Through (x ++ y) g j := by
  obtain ⟨u,a,v,rfl,rfl,r,t⟩ := h
  exact ⟨u,a,v ++ y,by simp,rfl,r,t⟩

theorem through_back {g j} (h : Through y g j) (x : Line P.Edge) :
    Through (x ++ y) (mass x + g) (x.length + j) := by
  obtain ⟨u,a,v,rfl,rfl,r,t⟩ := h
  exact ⟨x ++ u,a,v,by simp,List.length_append.symm,
    by rw [mass_append]; omega,by rw [mass_append]; omega⟩

end WeakUnits.Rewriting
