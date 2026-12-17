module
public import WeakUnits.WireWindow

@[expose] public section

/-!
# Full occurrences

A block stores an unwhiskered history, its input and output ports in
the drawing, and the list of boxes. An occurrence also gives a way of
performing this list consecutively in the ambient diagram.
-/
namespace WeakUnits.Rewriting
open Line Orders

variable {P : Rules} {E : Type} {d : E → Tile P} {p q : List E}
    {x y : Line P.Edge} {u v : Word P} {l k : History P}

structure Block (d : E → Tile P) where
  left : Nat
  lower : Line P.Edge
  upper : Line P.Edge
  code : List E
  body : History P
  inside : Interior d left lower code body upper
  full : Full (read lower) body

namespace Block
variable (B : Block d)
def right := B.left + mass B.lower
def covers (i : Nat) : Prop := B.left ≤ i ∧ i < B.right
def occurs (p : List E) : Prop := ∃ a b, Route (overlap d) p (a ++ B.code ++ b)

theorem used : B.code ≠ [] := by
  intro e
  exact B.full.1 (List.length_eq_zero_iff.mp
    (B.inside.plot.length.symm.trans (congrArg List.length e)))

theorem balance : mass B.lower = mass B.upper := B.inside.plot.mass_eq

theorem lower_ne : B.lower ≠ [] := by
  obtain ⟨a,t⟩ := List.exists_mem_of_ne_nil _ B.used
  have p := B.inside.plot.inside t
  intro e
  rw [e,mass_nil] at p
  exact Nat.not_lt_of_ge p
    (Nat.lt_of_le_of_lt (Nat.zero_le _) ((Tile.relative B.left (d a)).pos))

theorem upper_ne : B.upper ≠ [] := by
  have p : 0 < mass B.upper := B.balance ▸ Line.pos B.lower_ne
  intro h
  rw [h,mass_nil] at p
  contradiction

theorem pos : B.left < B.right := Nat.lt_add_of_pos_right (Line.pos B.lower_ne)

theorem support (i) : B.covers i ↔ Hit d B.code i := B.inside.support B.full i

/-- The interface of the block is forced in every schedule in which
these boxes occur consecutively in the given internal order. -/
theorem replay (g : Plot d x B.code l y) :
    ∃ u v, mass u = B.left ∧ x = u ++ B.lower ++ v ∧
      y = u ++ B.upper ++ v ∧ l = frame (read u) (read v) B.body := by
  obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil _ B.lower_ne
  have f : ∃ u : Line P.Edge, mass u = B.left := by
    by_cases e : B.left = 0
    · exact ⟨[],e.symm⟩
    exact ⟨[⟨a.label,B.left,Nat.pos_of_ne_zero e⟩],by simp⟩
  obtain ⟨w,pw⟩ := f
  have h := B.inside.insert pw []
  have q : Contains (w ++ B.lower ++ []) B.left B.lower := ⟨w,[],pw,rfl⟩
  obtain ⟨u,v,pos,rfl⟩ := h.recognize g q B.lower_ne (fun i a b => (B.support i).mp ⟨a,b⟩)
  obtain ⟨e,k⟩ := g.det (B.inside.insert pos v)
  exact ⟨u,v,pos,rfl,k,e⟩

/-- Every unwhiskered full subhistory in a drawing supplies a block. -/
theorem extract {z z' : Word P} (t : Plot d x p (frame u v l) y) (run : Run z l z')
    (full : Full z l) :
    ∃ B : Block d, B.code = p ∧ B.body = l ∧ read B.lower = z ∧ read B.upper = z' ∧
      ∃ a c, read a = u ∧ read c = v ∧ mass a = B.left ∧
        x = a ++ B.lower ++ c ∧ y = a ++ B.upper ++ c := by
  have e : read x = u ++ z ++ v := by
    cases l with
    | nil => exact False.elim (full.1 rfl)
    | cons s l =>
      exact (Run.cons_iff.mp t.run).1.trans (by
        rw [Step.src_pad,(Run.cons_iff.mp run).1])
  obtain ⟨am,c,rfl,ac,rfl⟩ := cut e
  obtain ⟨a,m,rfl,rfl,rfl⟩ := cut ac
  obtain ⟨n,rfl,h⟩ := t.peel run
  have g := h.plot.run.dst_eq run
  exact ⟨⟨mass a,m,n,p,l,h,full⟩,rfl,rfl,rfl,g,a,c,rfl,rfl,rfl,rfl,rfl⟩

def atom (d : E → Tile P) (a : E) : Block d where
  left := (d a).left
  lower := (d a).lower
  upper := (d a).upper
  code := [a]
  body := [⟨[],(d a).rule,[]⟩]
  inside := by
    refine ⟨by simp,?_⟩
    have f := Draw.place (a := (d a).relative (d a).left) [] [] (by simp [Tile.relative])
    simp only [List.nil_append,List.append_nil,Tile.relative,read_nil] at f
    exact .cons f (.nil _)
  full := by
    refine ⟨by simp,?_⟩
    intro i t j k
    rw [(d a).src] at t
    cases k with
    | cons b _ =>
      simp only [Step.bypass,List.length_nil] at b
      rcases b with p|⟨_,_,_⟩ <;> omega

end Block
end WeakUnits.Rewriting
