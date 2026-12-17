module
public import WeakUnits.DisjointOrder
public import WeakUnits.FramedFactors

@[expose] public section

/-! # Juxtaposing independently drawn diagrams without changing their names -/
namespace WeakUnits.Rewriting
open Line Orders Words
variable {P : Rules} {I J : Type} {d : I → Tile P} {e : J → Tile P}
    {x y : Line P.Edge} {s : List I} {l : History P}

theorem Plot.relabel (g : I → J) (k : ∀ i, e (g i) = d i) (h : Plot d x s l y) :
    Plot e x (s.map g) l y := by
  induction h with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (by rw [k]; exact a) ih

def Tile.moveRight (u : Nat) (b : Tile P) : Tile P := {b with left := u + b.left}

@[simp] theorem Tile.unshift (u : Nat) (b : Tile P) : (b.moveRight u).relative u = b := by
  simp [relative,moveRight]

namespace Board
variable (A B : Board P)

def rel := flow A.tile A.order

def events : Events (model2 P) A.state A.Event where
  base := A.order
  nodup := A.nodup
  all := A.finite
  rel := A.rel
  irr := (flow_order A.tile A.nodup).1
  trans := (flow_order A.tile A.nodup).2
  start := ((schedule_iff A.tile A.nodup A.finite).mp (.refl _)).2
  run w l := Route (overlap A.tile) A.order w ∧ Plot A.tile A.input w l A.output
  schedule perm ext := by
    have t := (schedule_iff A.tile A.nodup A.finite).mpr ⟨perm,ext⟩
    obtain ⟨_,h,_⟩ := A.plot.permute t
    exact ⟨_,t,h⟩
  valid := by
    intro l
    change (Cell.ofPath A.path).Presents l ↔ _
    rw [Cell.presents_iff]
    constructor
    · intro t
      obtain ⟨_,g,r⟩ := A.plot.move t
      exact ⟨_,r,g⟩
    rintro ⟨_,k,g⟩
    exact A.plot.exchange_iff.mpr ⟨_,g,slices k⟩
  orders h := (schedule_iff A.tile A.nodup A.finite).mp h.1
  size h := h.2.length
  named h g := h.2.rigid g.2 ((slices h.1).symm.trans (slices g.1))
  actual h g := (h.2.det g.2).1
  lift h e := by
    obtain ⟨_,_,_,_,a,b,g,r⟩ := h.2.lift_at e
    exact ⟨_,_,_,_,a,b,h.1.trans r,g⟩
  exchange h ne _ := by
    have dis := apart_adjacent h.1 ne
    obtain ⟨k,g,a⟩ := h.2.exchange_at dis
    exact ⟨_,⟨h.1.trans (.swap _ _ _ _ dis (fun v => dis (Tile.symm v))),g⟩,a⟩

def tiles : A.Event ⊕ B.Event → Tile P :=
  Sum.elim A.tile (Tile.moveRight (mass A.input) ∘ B.tile)

theorem left_plot {p : List A.Event} (u : Plot A.tile x p l y) (v : Line P.Edge) :
    Plot (A.tiles B) (x ++ v) (p.map Sum.inl) (frame [] (read v) l) (y ++ v) := by
  have t : Interior (A.tiles B) 0 x (p.map Sum.inl) l y :=
    ⟨fun _ _ => Nat.zero_le _,u.relabel Sum.inl (by intro i; simp [tiles,Tile.relative])⟩
  simpa using t.insert (u := []) rfl v

theorem right_plot {q : List B.Event} (t : Plot B.tile x q l y)
    (u : Line P.Edge) (h : mass u = mass A.input) :
    Plot (A.tiles B) (u ++ x) (q.map Sum.inr) (frame (read u) [] l) (u ++ y) := by
  have k : Interior (A.tiles B) (mass A.input) x (q.map Sum.inr) l y := by
    refine ⟨?_,t.relabel Sum.inr (by intro i; simp [tiles])⟩
    intro i m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact Nat.le_add_right _ _
  simpa using k.insert h []

def tensor : Board P where
  Event := A.Event ⊕ B.Event
  tile := A.tiles B
  input := A.input ++ B.input
  output := A.output ++ B.output
  order := sumList A.order B.order
  steps := (A.path.tensor B.path).steps
  nodup := (Enumerates.sum ⟨A.nodup,A.finite⟩ ⟨B.nodup,B.finite⟩).1
  finite := (Enumerates.sum ⟨A.nodup,A.finite⟩ ⟨B.nodup,B.finite⟩).2
  plot := (A.left_plot B A.plot B.input).append
    (A.right_plot B B.plot A.output A.plot.mass_eq.symm)

theorem tensor_state : (A.tensor B).state = A.state.tensor B.state :=
  Cell.eq.mpr ⟨read_append _ _,.refl _⟩

end Board
end WeakUnits.Rewriting
