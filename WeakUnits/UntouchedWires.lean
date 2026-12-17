module
public import WeakUnits.WireFull
public import WeakUnits.BoundaryRanks

@[expose] public section

/-! # An untouched input of a tensor is untouched in the corresponding factor -/
namespace WeakUnits.Rewriting
variable {P : Rules} {l k : History P} {x y : Word P} {i j : Nat}

namespace Unused

theorem split (h : Unused (l ++ k) i j) : ∃ t, Unused l i t ∧ Unused k t j := by
  induction l generalizing i with
  | nil => exact ⟨i,.nil _,h⟩
  | cons a l ih =>
    cases h with
    | cons u v =>
      obtain ⟨t,l,r⟩ := ih v
      exact ⟨t,.cons u l,r⟩

theorem erase_right (h : Unused (frame [] x l) i j) : Unused l i j := by
  induction l generalizing i with
  | nil => cases h; exact .nil _
  | cons a l ih =>
    cases h with
    | cons u v => exact .cons u (ih v)

theorem erase_left (h : Unused (frame x [] l) (x.length+i) j) : ∃ t, Unused l i t := by
  induction l generalizing i with
  | nil => exact ⟨i,.nil _⟩
  | cons a l ih =>
    cases h with
    | @cons _ _ _ m _ u v =>
      simp only [Step.bypass,Step.pad,List.length_append] at u
      rcases u with ⟨p,rfl⟩|⟨r,p,rfl⟩
      · obtain ⟨t,g⟩ := ih v
        exact ⟨t,.cons (.inl ⟨by omega,rfl⟩) g⟩
      simp only [Nat.add_assoc] at v
      obtain ⟨t,g⟩ := ih v
      exact ⟨t,.cons (.inr ⟨r,by omega,by omega⟩) g⟩

theorem outside (r : Run x l y) (h : Unused l (x.length+i) j) :
    j = y.length+i := by
  induction r with
  | nil => cases h; rfl
  | @cons _ _ a _ e r ih =>
    cases e
    cases h with
    | @cons _ _ _ m _ u v =>
      have w : m = a.dst.length+i := by
        simp only [Step.bypass,Step.src,Step.dst,List.length_append] at u ⊢
        rcases u with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
      rw [w] at v
      exact ih v

end Unused

theorem Full.tensor {p q : Path P} (a : Full p.src p.steps) (b : Full q.src q.steps) :
    Full (p.tensor q).src (p.tensor q).steps := by
  constructor
  · exact fun k => a.1 (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp k).1)
  intro i hi j h
  change i < (p.src ++ q.src).length at hi
  rw [List.length_append] at hi
  obtain ⟨m,u,v⟩ := Unused.split (l := frame [] q.src p.steps) (k := frame p.dst [] q.steps) h
  by_cases t : i < p.src.length
  · exact a.2 i t m u.erase_right
  let r := i - p.src.length
  have s : i = p.src.length + r := by unfold r; omega
  rw [s] at u
  rw [u.erase_right.outside p.runs] at v
  obtain ⟨k,w⟩ := v.erase_left
  exact b.2 r (by omega) k w

theorem Full.seq {p q : Path P} (a : Full p.src p.steps) (e : p.dst = q.src) :
    Full (p.seq q e).src (p.seq q e).steps := by
  refine ⟨fun h => a.1 (List.append_eq_nil_iff.mp h).1,?_⟩
  intro i hi j h
  obtain ⟨m,u,_⟩ := Unused.split (l := p.steps) (k := q.steps) h
  exact a.2 i hi m u

end WeakUnits.Rewriting
