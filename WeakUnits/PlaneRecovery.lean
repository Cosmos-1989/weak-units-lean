module
public import WeakUnits.BoardOrder

@[expose] public section

/-! # The input position determines both factors of a horizontal cut -/
namespace WeakUnits.Rewriting
open Line Orders
variable {P : Rules} {E : Type} {d : E → Tile P}
    {x y z w : Line P.Edge} {p q r s : List E} {l k : History P}

theorem Plot.horizontal {a b : Path P}
    (h : Plot d (x ++ y) p (a.tensor b).steps z)
    (i : read x = a.src) (j : read y = b.src) :
    ∃ u v f g, p = u ++ v ∧ z = f ++ g ∧
      Plot d x u a.steps f ∧ Interior d (mass x) y v b.steps g := by
  obtain ⟨z',u,v,m,h,k⟩ := h.split_steps
  have t : Plot d ([] ++ x ++ y) u (frame (read []) (read y) a.steps) z' := by
    simpa only [List.nil_append,read_nil,j] using h
  obtain ⟨f,e,r⟩ := t.peel (w := a.dst) (by rw [i]; exact a.runs)
  have first : Plot d x u a.steps f := by
    have g := r.plot
    have b : Tile.relative (P := P) (mass ([] : Line P.Edge)) ∘ d = d :=
      funext fun x => by simp [Tile.relative]
    rwa [b] at g
  have e' : read f = a.dst := first.run.dst_eq (by rw [i]; exact a.runs)
  have l : Plot d (f ++ y ++ []) v (frame (read f) (read []) b.steps) z := by
    rw [e,List.nil_append] at k
    simpa only [List.append_nil,e',read_nil] using k
  obtain ⟨g,n,b⟩ := l.peel (w := b.dst) (by rw [j]; exact b.runs)
  rw [List.append_nil] at n
  rw [← first.mass_eq] at b
  exact ⟨_,_,_,_,m,n,first,b⟩

theorem Plot.horizontal_mem {z' w' : Line P.Edge} {l' k' : History P}
    (h : Plot d x p l z) (u : Interior d (mass x) y q k w)
    (g : Plot d x r l' z') (v : Interior d (mass x) y s k' w')
    (e : (p ++ q).Perm (r ++ s)) :
    (∀ i, i ∈ p ↔ i ∈ r) ∧ (∀ i, i ∈ q ↔ i ∈ s) := by
  have dis {a b : List E} {m n : History P} {f t : Line P.Edge}
      (h : Plot d x a m f) (u : Interior d (mass x) y b n t)
      (i) (j : i ∈ a) (k : i ∈ b) : False :=
    Nat.not_lt_of_ge (Nat.le_trans (h.inside j) (u.offset i k)) (d i).pos
  constructor
  · intro i
    exact ⟨fun j => (List.mem_append.mp (e.mem_iff.mp (List.mem_append_left _ j))).resolve_right
      (dis h v i j),fun j => (List.mem_append.mp (e.mem_iff.mpr (List.mem_append_left _ j))).resolve_right
      (dis g u i j)⟩
  intro i
  exact ⟨fun j => (List.mem_append.mp (e.mem_iff.mp (List.mem_append_right _ j))).resolve_left
    (fun k => dis g u i k j),fun j =>
    (List.mem_append.mp (e.mem_iff.mpr (List.mem_append_right _ j))).resolve_left
      (fun k => dis h v i k j)⟩

theorem Plot.eq_of_route {z'} (h : Plot d x p l z) (g : Plot d x q k z')
    (r : Route (overlap d) p q) : Exchange l k := by
  obtain ⟨_,f,e⟩ := h.permute r
  exact (f.det g).1 ▸ e

theorem Cell.tensor_inj {a b c f : Cell P} (pos : a.src.length = c.src.length)
    (h : a.tensor b = c.tensor f) : a = c ∧ b = f := by
  obtain ⟨a,rfl⟩ := a.rep
  obtain ⟨b,rfl⟩ := b.rep
  obtain ⟨c,rfl⟩ := c.rep
  obtain ⟨f,rfl⟩ := f.rep
  obtain ⟨e,m⟩ := Cell.eq.mp h
  obtain ⟨i,j⟩ := by_length (p := a.src) (q := b.src) (r := c.src) (s := f.src) e pos
  obtain ⟨D,r⟩ := Board.draw (a.tensor b)
  have w : Plot D.tile D.input D.order (a.tensor b).steps D.output :=
    (congrArg Path.steps r : D.steps = _) ▸ D.plot
  obtain ⟨X,Y,z,u,v⟩ := cut (u := a.src) (v := b.src)
    (show read D.input = (a.tensor b).src from congrArg Path.src r)
  rw [z] at w
  obtain ⟨_,w',r'⟩ := w.move m
  obtain ⟨p,q,_,_,t,_,h,k⟩ := w.horizontal u v
  obtain ⟨p',q',_,_,t',_,h',k'⟩ := w'.horizontal (u.trans i) (v.trans j)
  rw [t,t'] at r'
  have nd := D.nodup
  rw [t] at nd
  obtain ⟨l,g⟩ := h.horizontal_mem k h' k' r'.perm
  have lp := internal (l := []) (m := []) (r := q) (n := q') r' nd l
  have rp := internal (l := p) (m := p') (r := []) (n := [])
    (by simpa using r') (by simpa using nd) g
  exact ⟨Cell.eq.mpr ⟨i,h.eq_of_route h' lp⟩,
    Cell.eq.mpr ⟨j,k.plot.eq_of_route k'.plot (relative_route rp k.offset)⟩⟩

end WeakUnits.Rewriting
