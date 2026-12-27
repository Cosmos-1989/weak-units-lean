module
public import WeakUnits.GapConsumers
public import WeakUnits.PlaneOrder

@[expose] public section

/-! # The wire graph of an ordered port diagram -/

namespace WeakUnits.Rewriting
open Line
namespace Connections
variable {P : Rules} {E : Type} {x y z : Line P.Edge} {l : History P} {p : List E}
  {i j k g : Nat} {a b e : E} {s : Step P} {d : E → Tile P} {t : Tile P}
/-- The graph on boxes obtained by forgetting only the port
indices of the actual output-to-input connections. -/
def Feeds (p : List E) (l : History P) (a b : E) := ∃ i j, Leads p l a i (some b) j

theorem edge_cons :
    Planar.sliceWire (slice d (e :: p)) a b ↔
      (e = a ∧ ∃ g, (d e).covers g ∧ (slice d p g)[0]? = some b) ∨
      Planar.sliceWire (slice d p) a b := by
  constructor
  · rintro ⟨g,k,x,y⟩
    by_cases m : (d e).covers g
    · rw [slice_hit m] at x y
      cases k with
      | zero => exact .inl ⟨Option.some.inj x,g,m,y⟩
      | succ k => exact .inr ⟨g,k,x,y⟩
    rw [slice_miss m] at x y
    exact .inr ⟨g,k,x,y⟩
  rintro (⟨rfl,g,m,h⟩|⟨g,k,x,y⟩)
  · refine ⟨g,0,?_⟩
    rw [slice_hit m]
    exact ⟨rfl,h⟩
  by_cases m : (d e).covers g
  · refine ⟨g,k+1,?_⟩
    rw [slice_hit m]
    exact ⟨x,y⟩
  refine ⟨g,k,?_⟩
  rw [slice_miss m]
  exact ⟨x,y⟩

/-- No transitive closure is used here. Consecutive boxes of a slice
are exactly the endpoints of an individual port connection. -/
theorem feeds_iff (h : Plot d x p l y) :
    Feeds p l a b ↔ Planar.sliceWire (slice d p) a b := by
  induction h with
  | nil =>
    constructor
    · rintro ⟨_,_,v⟩
      cases v
    rintro ⟨g,k,t,_⟩
    change ([] : List E)[k]? = some a at t
    simp at t
  | @cons x y z e s l p f h ih =>
    rw [edge_cons,← ih]
    constructor
    · rintro ⟨_,_,u⟩
      cases u with
      | here v w =>
        obtain ⟨g,m,t⟩ := output_gap f v
        exact .inl ⟨rfl,g,m,(first_box h t).mp ⟨_,w⟩⟩
      | later v => exact .inr ⟨_,_,v⟩
    rintro (⟨rfl,g,m,t⟩|⟨_,_,v⟩)
    · obtain ⟨i,u,w⟩ := gap_output f m
      obtain ⟨j,v⟩ := (first_box h w).mpr t
      exact ⟨i,j,.here u v⟩
    exact ⟨_,_,.later v⟩

theorem flow_eq (h : Plot d x p l y) :
    flow d p = Relation.TransGen (Feeds p l) :=
  congrArg Relation.TransGen (funext fun _ => funext fun _ => propext (feeds_iff h).symm)

end Connections
end WeakUnits.Rewriting
