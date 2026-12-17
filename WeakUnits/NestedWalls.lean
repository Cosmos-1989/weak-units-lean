module
public import WeakUnits.PlaneWalls

@[expose] public section

/-! # Common refinement of two horizontal cuts -/
namespace WeakUnits.Rewriting
open Line
variable {P : Rules} {E : Type} {d : E → Tile P}
    {x y z : Line P.Edge} {p : List E} {a b c f : Cell P}

theorem Plot.wall {a b : Path P} (h : Plot d (x ++ y) p (a.tensor b).steps z)
    (i : read x = a.src) (j : read y = b.src) :
    ∀ t ∈ p, (d t).misses (mass x) := by
  obtain ⟨u,v,_,_,e,_,r,s⟩ := h.horizontal i j
  intro t ht
  rw [e] at ht
  exact (List.mem_append.mp ht).imp r.inside (s.offset t)

theorem Cell.nested (h : a.tensor b = c.tensor f) (le : a.src.length ≤ c.src.length) :
    ∃ m, c = a.tensor m ∧ b = m.tensor f := by
  obtain ⟨a,rfl⟩ := a.rep
  obtain ⟨b,rfl⟩ := b.rep
  obtain ⟨c,rfl⟩ := c.rep
  obtain ⟨f,rfl⟩ := f.rep
  obtain ⟨eq,ex⟩ := Cell.eq.mp h
  obtain ⟨m,g,k⟩ := cut_length (p := a.src) (q := b.src) (r := c.src) (s := f.src) eq le
  obtain ⟨D,r⟩ := Board.draw (a.tensor b)
  have w : Plot D.tile D.input D.order (a.tensor b).steps D.output :=
    (congrArg Path.steps r : D.steps = _) ▸ D.plot
  obtain ⟨X,Y,z,u,v⟩ := cut (u := a.src) (v := b.src)
    (show read D.input = (a.tensor b).src from congrArg Path.src r)
  rw [z] at w
  have misses := w.wall u v
  obtain ⟨R,S,rfl,i,j⟩ := cut (v.trans k)
  obtain ⟨_,t,route⟩ := w.move ex
  rw [← List.append_assoc] at t
  have e : read (X ++ R) = c.src := by rw [read_append,u,i,g]
  obtain ⟨p,q,_,_,l,_,left,_⟩ := t.horizontal e j
  obtain ⟨L,M,hL,_,d⟩ := left.separate fun i hi => misses i
    (route.perm.mem_iff.mpr (l.symm ▸ List.mem_append_left _ hi))
  have t' : Cell.ofPath c = L.tensor M := ((Cell.eq (q := left.asPath)).mpr ⟨e.symm,Exchange.refl _⟩).trans d
  rw [t',Cell.horizontal] at h
  obtain ⟨rfl,h'⟩ := Cell.tensor_inj (a := Cell.ofPath a) (c := L) (congrArg List.length (u.symm.trans hL.symm)) h
  exact ⟨M,t',h'⟩

theorem Cell.box_indecomposable {i : P.Box} (h : a.tensor b = Cell.box P i) :
    a.src = [] ∨ b.src = [] := by
  obtain ⟨a,rfl⟩ := a.rep
  obtain ⟨b,rfl⟩ := b.rep
  have t : [Step.mk (P := P) [] i []] = frame [] b.src a.steps ++ frame a.dst [] b.steps :=
    (Cell.eq.mp h).2.symm.short (Nat.le_refl _)
  cases e : a.steps with
  | nil =>
    have r := a.runs
    rw [e] at r t
    have eq : a.src = a.dst := (Run.nil _).dst_eq r
    cases r : b.steps with
    | nil => rw [r] at t; cases t
    | cons s l =>
      rw [r] at t
      have k := congrArg Step.left (List.cons.inj t).1
      change [] = a.dst ++ s.left at k
      exact .inl (eq.trans (List.append_eq_nil_iff.mp k.symm).1)
  | cons s l =>
    rw [e] at t
    have k := congrArg Step.right (List.cons.inj t).1
    change [] = s.right ++ b.src at k
    exact .inr (List.append_eq_nil_iff.mp k.symm).2

end WeakUnits.Rewriting
