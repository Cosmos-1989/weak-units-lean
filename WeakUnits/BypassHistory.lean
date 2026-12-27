module
public import WeakUnits.BypassStep

@[expose] public section

/-! # Persistence of a single input wire across vertical composition -/
namespace WeakUnits.Rewriting
namespace Bypass
variable {P : Rules} {x y : Word P} {l : History P} {i j : Nat} {s : Step P}
variable {p q : Cell P} {k : Nat}

theorem Split.bound (h : Split p i j) : j < p.dst.length := by
  obtain ⟨u,a,v,rfl,_,rfl⟩ := h
  rw [Cell.dst_tensor,Cell.dst_tensor]
  change u.dst.length < (u.dst ++ a :: v.dst).length
  simp

theorem Split.seq (h : Split p i j) (h' : Split q j k) (r : p.dst = q.src) :
    Split (p.seq q) i k := by
  obtain ⟨u,a,v,rfl,rfl,rfl⟩ := h
  obtain ⟨b,c,d,rfl,t,rfl⟩ := h'
  simp only [Cell.dst_tensor,Cell.src_tensor] at r
  change u.dst ++ a :: v.dst = b.src ++ c :: d.src at r
  obtain ⟨x,y⟩ := List.append_inj r t
  obtain ⟨rfl,z⟩ := List.cons.inj y
  refine ⟨u.seq b,a,v.seq d,?_,by rw [Cell.src_seq x],by rw [Cell.dst_seq x]⟩
  have w : ((Cell.id [a]).tensor v).dst = ((Cell.id [a]).tensor d).src := by
    rw [Cell.dst_tensor,Cell.src_tensor,z]
    rfl
  have l : (Cell.id (P := P) [a]).seq (Cell.id [a]) = Cell.id [a] :=
    Cell.left (Cell.id [a])
  rw [← Cell.interchange x w,← Cell.interchange (a := Cell.id [a])
    (b := Cell.id [a]) rfl z,l]

/-- At the common boundary equality of the *position* of the
surviving wire pins down both subwords and the label in between. -/
theorem history (h : Run x l y) (r : Unused l i j) (b : i < x.length) :
    Split (Cell.ofPath ⟨x,y,l,h⟩) i j := by
  induction r generalizing x with
  | nil n =>
    cases h
    exact idle b
  | @cons l s i k j a _ ih =>
    cases h with
    | cons e t =>
      subst x
      have v := one a b
      rw [Cell.split rfl t]
      exact v.seq (ih t v.bound) rfl

/-- Every diagram with no boxes is an identity. Any other failure
of fullness splits off an identity on a *single* generating edge. -/
theorem dichotomy (p : Path P) (h : ¬ Full p.src p.steps) :
    Cell.count (Cell.ofPath p) = 0 ∨ ∃ i j, Split (Cell.ofPath p) i j := by
  by_cases e : p.steps = []
  · exact .inl (List.length_eq_zero_iff.mpr e)
  apply Or.inr
  exact Classical.byContradiction fun l => h ⟨e,fun i b j u => l ⟨i,j,history p.runs u b⟩⟩

end Bypass
end WeakUnits.Rewriting
