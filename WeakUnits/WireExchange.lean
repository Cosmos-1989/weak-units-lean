module
public import WeakUnits.Coordinates

@[expose] public section

/-!
# Geometric and syntactic exchange

The two descriptions use different data. One compares the intervals
of two drawn tiles. The other compares the two exterior words in a
history. Nonempty widths identify both tests with an order of cuts in
a single intermediate frontier. The square keeps both outer frontiers.
-/
namespace WeakUnits.Rewriting
open Line
variable {P : Rules} {a b : Tile P} {s t : Step P} {x y z : Line P.Edge}

/- At two consecutive steps either the first box is to the left of
the second, or the second is to the left of the first, or they overlap. -/
namespace Draw

theorem unpack (h : Draw a x s y) :
    ∃ l r, mass l = a.left ∧ x = l ++ a.lower ++ r ∧ y = l ++ a.upper ++ r ∧
      s = ⟨read l,a.rule,read r⟩ := by
  cases h with
  | place l r e => exact ⟨l,r,e,rfl,rfl,rfl⟩

theorem forward (f : Draw a x s y) (g : Draw b y t z) :
    a.right ≤ b.left ↔ s.left.length + (P.output s.rule).length ≤ t.left.length := by
  obtain ⟨l,r,u,_,rfl,rfl⟩ := f.unpack
  obtain ⟨l',r',v,e,_,rfl⟩ := g.unpack
  change a.right ≤ b.left ↔ (read l).length + (P.output a.rule).length ≤ (read l').length
  rw [List.append_assoc l' b.lower r'] at e
  rw [Tile.right,← u,← v,a.balance,← mass_append,← a.dst,read_length,read_length,
    read_length,← List.length_append]
  constructor
  · intro h
    obtain ⟨i,p,_⟩ := gap e h
    simp only [p,List.length_append]
    omega
  · intro h
    obtain ⟨i,p,_⟩ := cut_length e h
    simp only [p,mass_append]
    omega

theorem backward (f : Draw a x s y) (g : Draw b y t z) :
    b.right ≤ a.left ↔ t.left.length + (P.input t.rule).length ≤ s.left.length := by
  obtain ⟨l,r,u,_,rfl,rfl⟩ := f.unpack
  obtain ⟨l',r',v,e,_,rfl⟩ := g.unpack
  change b.right ≤ a.left ↔ (read l').length + (P.input b.rule).length ≤ (read l).length
  rw [List.append_assoc l a.upper r] at e
  rw [Tile.right,← u,← v,← mass_append,← b.src,read_length,read_length,
    read_length,← List.length_append]
  constructor
  · intro h
    obtain ⟨i,p,_⟩ := gap e.symm h
    simp only [p,List.length_append]
    omega
  · intro h
    obtain ⟨i,p,_⟩ := cut_length e.symm h
    simp only [p,mass_append]
    omega

theorem lr (f : Draw a x s y) (g : Draw b y t z) (h : a.right ≤ b.left) :
    ∃ u v w : Word P, s = NW u v w a.rule b.rule ∧ t = SE u v w a.rule b.rule ∧
    ∃ mid, Draw b x (NE u v w a.rule b.rule) mid ∧ Draw a mid (SW u v w a.rule b.rule) z := by
  obtain ⟨l,r,u,rfl,rfl,rfl⟩ := f.unpack
  obtain ⟨l',r',v,e,rfl,rfl⟩ := g.unpack
  rw [Tile.right,← u,← v,a.balance,← mass_append] at h
  rw [List.append_assoc l' b.lower r'] at e
  obtain ⟨m,rfl,rfl⟩ := gap e h
  refine ⟨read l,read m,read r',?_,?_,(l ++ a.lower ++ m) ++ b.upper ++ r',?_,?_⟩
  · simp [NW,b.src]
  · simp [SE,a.dst]
  · have p : mass (l ++ a.lower ++ m) = b.left := by
      rw [mass_append,mass_append,a.balance,← mass_append,← mass_append]
      exact v
    simpa [NE,a.src] using Draw.place (a := b) (l ++ a.lower ++ m) r' p
  · simpa [SW,b.dst] using Draw.place (a := a) l (m ++ b.upper ++ r') u

theorem rl (f : Draw a x s y) (g : Draw b y t z) (h : b.right ≤ a.left) :
    ∃ u v w : Word P, s = NE u v w b.rule a.rule ∧ t = SW u v w b.rule a.rule ∧
    ∃ mid, Draw b x (NW u v w b.rule a.rule) mid ∧ Draw a mid (SE u v w b.rule a.rule) z := by
  obtain ⟨l,r,u,rfl,rfl,rfl⟩ := f.unpack
  obtain ⟨l',r',v,e,rfl,rfl⟩ := g.unpack
  rw [Tile.right,← u,← v,← mass_append] at h
  rw [List.append_assoc l a.upper r] at e
  obtain ⟨m,rfl,rfl⟩ := gap e.symm h
  refine ⟨read l',read m,read r,(by simp [NE,b.src]),(by simp [SW,a.dst]),
    (l' ++ b.upper ++ m) ++ a.lower ++ r,?_,?_⟩
  · simpa [NW,a.src] using Draw.place (a := b) l' (m ++ a.lower ++ r) v
  · have p : mass (l' ++ b.upper ++ m) = a.left := by
      rw [mass_append,mass_append,← b.balance,← mass_append,← mass_append]
      exact u
    simpa [SE,b.dst] using Draw.place (a := a) (l' ++ b.upper ++ m) r p

theorem swap (f : Draw a x s y) (g : Draw b y t z) (h : ¬ a.meets b) :
    ∃ s' t' mid, Draw b x s' mid ∧ Draw a mid t' z ∧ Exchange [s,t] [s',t'] := by
  rcases (a.apart b).mp h with p|p
  · obtain ⟨u,v,w,rfl,rfl,mid,l,r⟩ := f.lr g p
    exact ⟨_,_,mid,l,r,Exchange.swap [] [] u v w a.rule b.rule⟩
  obtain ⟨u,v,w,rfl,rfl,mid,l,r⟩ := f.rl g p
  exact ⟨_,_,mid,l,r,(Exchange.swap [] [] u v w b.rule a.rule).symm⟩

end Draw
end WeakUnits.Rewriting
