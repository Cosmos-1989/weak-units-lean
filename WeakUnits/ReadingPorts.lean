module
public import WeakUnits.FeedingGraph

@[expose] public section

/-! # Port indices in integral coordinates -/

namespace WeakUnits.Rewriting
open Line
namespace Connections
variable {P : Rules} {E : Type} {x y z : Line P.Edge} {l : History P} {p : List E}
  {i j k g : Nat} {a b e : E} {s : Step P} {d : E → Tile P} {t : Tile P}
/-- A gap belongs to a specified input or output port of a tile.
Its local coordinate is relative to the left endpoint of the tile. -/
def InPort (t : Tile P) (g i : Nat) :=
  ∃ k, g = t.left + k ∧ Through t.lower k i

def OutPort (t : Tile P) (g i : Nat) :=
  ∃ k, g = t.left + k ∧ Through t.upper k i

theorem InPort.one {t : Tile P} (h : InPort t g i) (k : InPort t g j) : i = j := by
  obtain ⟨u,rfl,v⟩ := h
  obtain ⟨w,e,a⟩ := k
  exact through_unique v ((Nat.add_left_cancel e).symm ▸ a)

theorem incoming (h : Draw t x s y) (v : t.covers g) (u : Through x g i) :
    ∃ j, Enters s i j ∧ InPort t g j := by
  cases h with
  | place w r a =>
    unfold Tile.covers Tile.right at v
    obtain ⟨j,b⟩ := through_exists (x := t.lower) (g := g - mass w) (by omega)
    have c := through_front (through_back b w) r
    rw [Nat.add_sub_of_le (by omega)] at c
    have e := through_unique u c
    exact ⟨j,⟨by simpa only [read_length] using e,
      by simpa only [← t.src,read_length] using (through_bound b).1⟩,_,by omega,b⟩

theorem outgoing (h : Draw t x s y) (v : OutPort t g j) :
    t.covers g ∧ j < (P.output s.rule).length ∧ Through y g (s.left.length + j) := by
  obtain ⟨k,rfl,w⟩ := v
  have t' := through_bound w
  cases h with
  | place u r a =>
    refine ⟨⟨by omega,?_⟩,?_,?_⟩
    · unfold Tile.right
      rw [t.balance]
      omega
    · simpa only [← t.dst,read_length] using t'.1
    simpa only [read_length,a] using through_front (through_back w u) r

theorem has_out (h : Draw t x s y) (b : j < (P.output s.rule).length) :
    ∃ g, OutPort t g j := by
  cases h
  have w : j < t.upper.length := by simpa only [← t.dst,read_length] using b
  obtain ⟨k,g⟩ := through_index w
  exact ⟨_,k,rfl,g⟩

/-- The first consumer records its actual input port. An empty
slice ends at an output of the whole diagram. -/
def Receive (d : E → Tile P) (y : Line P.Edge) (g : Nat) (p : List E) :
    Option E → Nat → Prop
  | none, j => p = [] ∧ Through y g j
  | some a, j => p[0]? = some a ∧ InPort (d a) g j

end Connections
end WeakUnits.Rewriting
