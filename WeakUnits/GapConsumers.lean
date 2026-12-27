module
public import WeakUnits.PortRigidity

@[expose] public section

/-! # Following output ports through integral drawings -/

namespace WeakUnits.Rewriting
open Line
namespace Connections
variable {P : Rules} {E : Type} {x y z : Line P.Edge} {l : History P} {p : List E}
  {i j k g : Nat} {a b e : E} {s : Step P} {d : E → Tile P} {t : Tile P}
theorem position (s : Step P) (i : Nat) : (∃ j, Enters s i j) ∨ ∃ j, s.bypass i j := by
  by_cases u : i < s.left.length
  · exact .inr ⟨i,.inl ⟨u,rfl⟩⟩
  by_cases v : i < s.left.length + (P.input s.rule).length
  · exact .inl ⟨i - s.left.length,by omega,by omega⟩
  exact .inr ⟨_,.inr ⟨i - (s.left.length + (P.input s.rule).length),by omega,rfl⟩⟩

/-- Tracking a boundary port gives the same first box along every
integer gap of the wire. -/
theorem first_box (h : Plot d x p l y) (t : Through x g i) :
    (∃ j, Follow p l i (some b) j) ↔ (slice d p g)[0]? = some b := by
  induction h generalizing i with
  | nil =>
    constructor
    · rintro ⟨_,k⟩
      cases k
    intro w
    cases w
  | @cons x y z a s l p f _ ih =>
    by_cases m : (d a).covers g
    · rw [slice_hit m]
      obtain ⟨j,u⟩ := (position s i).resolve_right (fun ⟨_,w⟩ => f.crossed m t w)
      constructor
      · rintro ⟨_,w⟩
        exact (Follow.unique (.enter u) w).1
      intro e
      obtain rfl := Option.some.inj (show some a = some b from e)
      exact ⟨j,.enter u⟩
    obtain ⟨k,u,r⟩ := f.missed m t
    rw [slice_miss m,← ih r]
    constructor
    · rintro ⟨_,w⟩
      cases w with
      | enter a => exact False.elim (exclusive a u)
      | pass v b =>
        obtain rfl := Step.bypass_det u v
        exact ⟨_,b⟩
    rintro ⟨j,w⟩
    exact ⟨j,.pass u w⟩

theorem output_gap (h : Draw t x s y) (v : j < (P.output s.rule).length) :
    ∃ g, t.covers g ∧ Through y g (s.left.length + j) := by
  cases h with
  | place u w r =>
    have h : j < t.upper.length := by simpa only [← t.dst,read_length] using v
    obtain ⟨g,b⟩ := through_index h
    have k := (through_bound b).2
    refine ⟨mass u + g,⟨by omega,?_⟩,?_⟩
    · unfold Tile.right
      rw [t.balance]
      omega
    simpa only [read_length] using through_front (through_back b u) w

theorem gap_output (h : Draw t x s y) (v : t.covers g) :
    ∃ j, j < (P.output s.rule).length ∧ Through y g (s.left.length + j) := by
  cases h with
  | place u w r =>
    unfold Tile.covers Tile.right at v
    obtain ⟨j,b⟩ := through_exists (x := t.upper) (g := g - mass u) (by rw [← t.balance]; omega)
    have a := through_front (through_back b u) w
    rw [Nat.add_sub_of_le (by omega)] at a
    rw [← t.dst,read_length,read_length]
    exact ⟨j,(through_bound b).1,a⟩

end Connections
end WeakUnits.Rewriting
