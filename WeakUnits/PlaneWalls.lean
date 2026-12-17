module
public import WeakUnits.Classifiers

@[expose] public section

/-! # Vertical lines which miss the interiors of all planar events -/
namespace WeakUnits.Rewriting
open Line
variable {P : Rules} {E : Type} {d : E → Tile P}
    {x y z : Line P.Edge} {p : List E} {l : History P}

def Tile.misses (b : Tile P) (k : Nat) := b.right ≤ k ∨ k ≤ b.left

theorem step_pad_right (a : Step P) (y : Word P) :
    Cell.ofPath (Path.ofStep (Step.pad [] y a)) =
      (Cell.ofPath (Path.ofStep a)).tensor (Cell.id y) := by
  refine Cell.eq.mpr ⟨?_,.refl _⟩
  simp [Path.ofStep,Step.src_pad,Path.tensor,Path.id]

theorem step_pad_left (a : Step P) (x : Word P) :
    Cell.ofPath (Path.ofStep (Step.pad x [] a)) =
      (Cell.id x).tensor (Cell.ofPath (Path.ofStep a)) := by
  refine Cell.eq.mpr ⟨?_,.refl _⟩
  simp [Path.ofStep,Step.src_pad,Path.tensor,Path.id]

theorem Draw.wall {t : Tile P} {s : Step P} (h : Draw t (x ++ y) s z)
    (k : t.misses (mass x)) :
    ∃ u v : Line P.Edge, ∃ a b : Cell P, z = u ++ v ∧ mass x = mass u ∧
      a.src = read x ∧ b.src = read y ∧ a.dst = read u ∧ b.dst = read v ∧
      Cell.ofPath (Path.ofStep s) = a.tensor b := by
  obtain ⟨w,r,e,hx,rfl,rfl⟩ := h.unpack
  rcases k with lt|lt
  · obtain ⟨m,g,rfl⟩ := gap hx.symm (by rw [mass_append,e]; exact lt)
    subst x
    let u := w ++ t.upper ++ m
    let b : Step P := ⟨read w,t.rule,read m⟩
    have v : Draw t (w ++ t.lower ++ m) b u := .place _ _ e
    refine ⟨u,y,Cell.ofPath (Path.ofStep b),Cell.id _,?_,v.mass_eq,v.src.symm,rfl,
      v.dst.symm,rfl,?_⟩
    · exact (List.append_assoc _ _ _).symm
    rw [read_append]
    exact step_pad_right b _
  rw [List.append_assoc] at hx
  obtain ⟨m,rfl,rfl⟩ := gap hx (by rw [e]; exact lt)
  let v := m ++ t.upper ++ r
  let b : Step P := ⟨read m,t.rule,read r⟩
  have g : Draw (t.relative (mass x)) (m ++ t.lower ++ r) b v := by
    apply Draw.place
    simp only [Tile.relative,← e,mass_append]
    omega
  refine ⟨x,v,Cell.id _,Cell.ofPath (Path.ofStep b),by simp [v],rfl,rfl,?_,rfl,
    g.dst.symm,?_⟩
  · rw [← List.append_assoc]
    exact g.src.symm
  rw [read_append]
  simpa [b,Step.pad,Line.read] using step_pad_left b (read x)

theorem Plot.head {s : Step P} {i : E} (a : Draw (d i) x s y) (q : Plot d y p l z) :
    Cell.ofPath (Plot.cons a q).asPath =
      (Cell.ofPath (Path.ofStep s)).seq (Cell.ofPath q.asPath) := by
  rw [Cell.seq_mk _ _ a.dst.symm]
  exact Cell.eq.mpr ⟨a.src,.refl _⟩

theorem Plot.separate (h : Plot d (x ++ y) p l z)
    (k : ∀ i ∈ p, (d i).misses (mass x)) :
    ∃ a b : Cell P, a.src = read x ∧ b.src = read y ∧ Cell.ofPath h.asPath = a.tensor b := by
  induction p generalizing x y l with
  | nil =>
    cases h
    exact ⟨Cell.id _,Cell.id _,rfl,rfl,Cell.eq.mpr ⟨read_append _ _,.refl _⟩⟩
  | cons i p ih =>
    cases h with
    | cons a q =>
      obtain ⟨u,v,g,w,rfl,e,s,t,b,c,l⟩ := a.wall (k i List.mem_cons_self)
      obtain ⟨f,r,hf,hr,eq⟩ := ih q (by
        rw [← e]
        exact fun j m => k _ (List.mem_cons_of_mem _ m))
      have m := b.trans hf.symm
      have n := c.trans hr.symm
      exact ⟨g.seq f,w.seq r,(Cell.src_seq m).trans s,(Cell.src_seq n).trans t,
        by rw [Plot.head a q,l,eq,Cell.interchange m n]⟩

end WeakUnits.Rewriting
