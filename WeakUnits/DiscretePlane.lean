module
public import WeakUnits.MaximalBase

@[expose] public section

/-! # An indecomposable planar antichain with a box is one generator -/
namespace WeakUnits.Rewriting
open Line Interval
variable {P : Rules} {E : Type} {d : E → Tile P} {p : List E}
    {x y z : Line P.Edge} {s : Step P} {l : History P} {i j : E}

theorem independent_head (k : ∀ a b, ¬ flow d (i::p) a b) (m : j ∈ p) :
    (d i).right ≤ (d j).left ∨ (d j).right ≤ (d i).left := by
  apply (Tile.apart _ _).mp
  rintro ⟨t,u,v⟩
  have g := flow_slice d (i::p) t
  rw [slice_hit u] at g
  exact k _ _ ((List.pairwise_cons.mp g).1 j (List.mem_filter.mpr
    ⟨m,(onGap_true _ _ _).mpr v⟩))

theorem Plot.no_wall (w : Plot d (x ++ y) p l z)
    (k : ∀ i ∈ p, (d i).misses (mass x))
    (h : (free P).row.Atom (Cell.ofPath w.asPath)) : x = [] ∨ y = [] := by
  obtain ⟨a,b,u,v,t⟩ := w.separate k
  rcases h a b ⟨rfl,t.symm⟩ with e|e
  · exact .inl (read_empty.mp (u.symm.trans (congrArg Cell.src (show a = Cell.id [] from e))))
  exact .inr (read_empty.mp (v.symm.trans (congrArg Cell.src (show b = Cell.id [] from e))))

theorem Plot.sole (w : Plot d x (i::p) l z)
    (k : ∀ a b, ¬ flow d (i::p) a b)
    (h : (free P).row.Atom (Cell.ofPath w.asPath)) :
    Cell.ofPath w.asPath = Cell.box P (d i).rule := by
  cases w with
  | cons a q =>
    rename_i _ _ l
    obtain ⟨u,v,t,rfl,rfl,rfl⟩ := a.unpack
    have pos := (d i).pos
    have dis := fun j m => independent_head k (j := j) m
    have n : v = [] := by
      have g : ∀ j ∈ i::p, (d j).misses (mass (u ++ (d i).lower)) := by
        intro j m
        rw [mass_append,t]
        rcases List.mem_cons.mp m with rfl|r
        · exact .inl (Nat.le_refl _)
        rcases dis _ r with f|f
        · exact .inr f
        exact .inl (Nat.le_trans f (Nat.le_of_lt pos))
      refine ((Plot.cons a q).no_wall g h).resolve_left fun e => ?_
      have b := congrArg Line.mass e
      rw [mass_append,mass_nil,t] at b
      unfold Tile.right at pos
      omega
    subst v
    have b : u = [] := by
      have w : Plot d (u ++ (d i).lower) (i::p) (⟨read u,(d i).rule,read []⟩::l) z := by
        rw [← List.append_nil (u ++ (d i).lower)]
        exact Plot.cons a q
      have g : ∀ j ∈ i::p, (d j).misses (mass u) := by
        intro j m
        rw [t]
        rcases List.mem_cons.mp m with rfl|r
        · exact .inr (Nat.le_refl _)
        rcases dis _ r with f|f
        · exact .inr (Nat.le_trans (Nat.le_of_lt pos) f)
        exact .inl f
      have h' : Cell.ofPath w.asPath = Cell.ofPath (Plot.cons a q).asPath :=
        Cell.eq.mpr ⟨congrArg Line.read (List.append_nil _).symm,.refl _⟩
      exact (w.no_wall g (h'.symm ▸ h)).resolve_right fun e =>
        P.positive _ ((d i).src.symm.trans (read_empty.mpr e))
    subst u
    have none : p = [] := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil _ ne
      have bound := q.inside m
      have v := (d j).pos
      have o := dis j m
      simp only [mass_append,mass_nil,Nat.zero_add,Nat.add_zero,← (d i).balance] at bound
      rw [mass_nil] at t
      unfold Tile.right at *
      omega
    subst p
    cases q
    exact Cell.eq.mpr ⟨by simp [Plot.asPath,(d i).src],.refl _⟩

theorem atom_discrete {a : Cell P} (atom : (free P).row.Atom a)
    (nonempty : a.count ≠ 0) (dis : ∀ i j, ¬ (planeBook P).R a i j) :
    ∃ i, a = Cell.box P i := by
  let D := (Board.exists_state a).choose
  have eq : D.state = a := (Board.exists_state a).choose_spec
  have g : ∀ i j, ¬ D.rel i j := by
    change ∀ i j, ¬ (Eq.mp (congrArg (fun x => Words.Events (model2 P) x D.Event)
      eq) D.events).rel i j at dis
    revert dis
    generalize a = b at eq ⊢
    cases eq
    exact id
  have t : D.order ≠ [] := fun e => nonempty (by
    rw [← eq]
    exact D.plot.length.symm.trans (congrArg List.length e))
  obtain ⟨i,p,m⟩ := List.exists_cons_of_ne_nil t
  have w := D.plot
  unfold Board.rel at g
  rw [m] at w g
  rw [← eq] at atom ⊢
  exact ⟨_,w.sole g atom⟩

end WeakUnits.Rewriting
