module
public import WeakUnits.WireFull
public import WeakUnits.WordFree

@[expose] public section

/-! # Splitting off a wire that bypasses a single rewriting step -/
namespace WeakUnits.Rewriting
namespace Bypass
variable {P : Rules} {x y : Word P} {l : History P} {i j : Nat} {s : Step P}
/-- The chosen input wire, together with the histories to its left and right. -/
def Split (p : Cell P) (i j : Nat) : Prop :=
  ∃ (u : Cell P) (a : P.Edge) (v : Cell P),
    p = u.tensor ((Cell.id [a]).tensor v) ∧ i = u.src.length ∧ j = u.dst.length

theorem cut {α : Type} {w : List α} (h : i < w.length) :
    ∃ u a v, w = u ++ a :: v ∧ i = u.length := by
  induction w generalizing i with
  | nil => cases h
  | cons a l ih =>
    cases i with
    | zero => exact ⟨[],a,l,rfl,rfl⟩
    | succ i =>
      obtain ⟨u,b,v,e,t⟩ := ih (Nat.lt_of_succ_lt_succ h)
      exact ⟨a::u,b,v,congrArg (List.cons a) e,congrArg Nat.succ t⟩

theorem units (x y : Word P) : Cell.id (P := P) (x ++ y) = (Cell.id x).tensor (Cell.id y) :=
  rfl

theorem idle (h : i < x.length) : Split (Cell.id (P := P) x) i i := by
  obtain ⟨u,a,v,rfl,t⟩ := cut h
  refine ⟨Cell.id u,a,Cell.id v,?_,t,t⟩
  exact (units u (a :: v)).trans (congrArg (Cell.tensor _) (units [a] v))

theorem one (b : s.bypass i j) (h : i < s.src.length) :
    Split (Cell.ofPath (Path.ofStep s)) i j := by
  rcases s with ⟨l,r,k⟩
  rcases b with ⟨t,rfl⟩ | ⟨m,rfl,rfl⟩
  · obtain ⟨u,a,v,e,b⟩ := cut (w := l) t
    subst l
    refine ⟨Cell.id u,a,Cell.ofPath (Path.ofStep ⟨v,r,k⟩),?_,b,b⟩
    rw [Cell.padded_box,Cell.padded_box]
    change ((Cell.id (u ++ a :: v)).tensor _).tensor _ = _
    rw [units u (a :: v),show Cell.id (P := P) (a :: v) = _ from units [a] v]
    simp only [Cell.horizontal]
  · have t : m < k.length := by
      simp only [Step.src,List.length_append] at h
      omega
    obtain ⟨u,a,v,e,b⟩ := cut t
    subst k
    refine ⟨Cell.ofPath (Path.ofStep ⟨l,r,u⟩),a,Cell.id v,?_,?_,?_⟩
    · rw [Cell.padded_box,Cell.padded_box]
      change (Cell.tensor _ _).tensor (Cell.id (u ++ a :: v)) = _
      rw [units u (a :: v),show Cell.id (P := P) (a :: v) = _ from units [a] v]
      simp only [Cell.horizontal]
    · change l.length + (P.input r).length + m = (l ++ P.input r ++ u).length
      simp only [List.length_append,b]
    change l.length + (P.output r).length + m = (l ++ P.output r ++ u).length
    simp only [List.length_append,b]

end Bypass
end WeakUnits.Rewriting
