module
public import WeakUnits.SelectedDiagrams

@[expose] public section

/-! # A history presentation of the selected nonunital diagrams -/
namespace WeakUnits.Rewriting
variable {P : Rules} {l k : History P} {x y : Word P} {i j : Nat}

inductive Built : Word P → History P → Word P → Prop where
  | box (i : P.Box) : Built (P.input i) [⟨[],i,[]⟩] (P.output i)
  | seq {x y z : Word P} {l k : History P} : Built x l y → Built y k z → Built x (l ++ k) z
  | tensor {x y z w : Word P} {l k : History P} : Built x l y → Built z k w →
      Built (x ++ z) (frame [] z l ++ frame y [] k) (y ++ w)
  | exchange {x y : Word P} {l k : History P} : Built x l y → Exchange l k → Built x k y

theorem Built.represents (h : Built x l y) :
    ∃ r : Run x l y, (Cell.ofPath ⟨x,y,l,r⟩).Selected := by
  induction h with
  | box i =>
    let p := Path.box P i
    have a : p.src = _ := Path.src_box _ _
    have b : p.dst = _ := Path.dst_box _ _
    rw [← a,← b]
    exact ⟨p.runs,Cell.Selected.box i⟩
  | @seq x y z l k _ _ u v =>
    obtain ⟨r,a⟩ := u
    obtain ⟨s,b⟩ := v
    refine ⟨r.append s,?_⟩
    exact (Cell.seq_mk ⟨x,y,l,r⟩ ⟨y,z,k,s⟩ rfl) ▸ Cell.Selected.seq rfl a b
  | @tensor x y z w l k _ _ u v =>
    obtain ⟨r,a⟩ := u
    obtain ⟨s,b⟩ := v
    exact ⟨((Path.mk x y l r).tensor ⟨z,w,k,s⟩).runs,Cell.Selected.tensor a b⟩
  | @exchange x y l k _ e ih =>
    obtain ⟨r,a⟩ := ih
    refine ⟨e.preserves.mp r,?_⟩
    rw [← (Cell.eq (p := ⟨x,y,l,r⟩) (q := ⟨x,y,k,e.preserves.mp r⟩)).mpr ⟨rfl,e⟩]
    exact a

theorem Built.full (h : Built x l y) : Run x l y ∧ Full x l ∧ x ≠ [] ∧ y ≠ [] := by
  obtain ⟨r,s⟩ := h.represents
  exact ⟨r,s.rep,s.positive⟩

theorem Cell.Selected.built {a : Cell P} (h : a.Selected) :
    ∃ p, a = Cell.ofPath p ∧ Built p.src p.steps p.dst := by
  induction h with
  | box i =>
    refine ⟨Path.box P i,rfl,?_⟩
    rw [Path.src_box,Path.dst_box]
    exact .box _
  | tensor _ _ h k =>
    obtain ⟨p,rfl,u⟩ := h
    obtain ⟨q,rfl,v⟩ := k
    exact ⟨p.tensor q,rfl,.tensor u v⟩
  | seq e _ _ h k =>
    obtain ⟨p,rfl,u⟩ := h
    obtain ⟨q,rfl,v⟩ := k
    have t : p.dst = q.src := e
    exact ⟨p.seq q e,Cell.seq_mk p q e,.seq u (t.symm ▸ v)⟩

theorem Cell.selected_iff {p : Path P} :
    (Cell.ofPath p).Selected ↔ Built p.src p.steps p.dst := by
  constructor
  · intro h
    obtain ⟨q,e,u⟩ := h.built
    have k := Cell.eq.mp e
    rw [k.1,Path.end_eq k]
    exact u.exchange k.2.symm
  exact fun h => h.represents.choose_spec

end WeakUnits.Rewriting
