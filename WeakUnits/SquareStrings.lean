module
public import WeakUnits.SquareNerve
public import WeakUnits.SingleColumnOrder

@[expose] public section

/-! # The eight points with their exact vertical strings in the typed quotient -/
namespace WeakUnits.Cells.Plane.SquareExample.Check
open Native Band
noncomputable section
open Panel Tiling
variable {x : Word}

def AtRow (s : StringOf x) (j : Nat) (u : Word) :=
  ∃ h : j < s.len, s.rows.single ⟨j,h⟩ = u

structure Corners (x : Word) where
  l : Bool → StringOf x
  r : Bool → StringOf x
  t : Bool → Bool → StringOf x

def Corners.node (d : Corners x) : (Bool ⊕ Bool) ⊕ (Bool × Bool) → StringOf x
  | .inl (.inl k) => d.l k
  | .inl (.inr i) => d.r i
  | .inr (i,k) => d.t i k

def Corners.labels (d : Corners x) :=
  (∀ k, (d.l k).len = 2 ∧ AtRow (d.l k) 0 (first k) ∧ AtRow (d.l k) 1 (lower k)) ∧
  (∀ i, (d.r i).len = 2 ∧ AtRow (d.r i) 0 (upper i) ∧ AtRow (d.r i) 1 (last i)) ∧
  ∀ i k, (d.t i k).len = 3 ∧ AtRow (d.t i k) 0 (first k) ∧
    AtRow (d.t i k) 1 (middle i k) ∧ AtRow (d.t i k) 2 (last i)

def Corners.edges (d : Corners x) :=
  ∀ i k, ColumnRefines (d.l k) (d.t i k) ∧ ColumnRefines (d.r i) (d.t i k)

def points : Corners word :=
  ⟨fun k => line (L k),fun i => line (R i),fun i k => line (T i k)⟩

theorem nodes (j) : points.node j = line (vertex j) := by
  rcases j with (k|i)|⟨i,k⟩ <;> rfl

theorem distinct_nodes : Function.Injective points.node :=
  fun a b e => distinct (line_injective ((nodes a).symm.trans (e.trans (nodes b))))

theorem edges : points.edges := fun i k =>
  ⟨(line_refines _ _).mpr (fromL i k).down,(line_refines _ _).mpr (fromR i k).down⟩

theorem reads (v : Vertex) (j : Nat) (u : Word) (h : j < v.shape.outer.len)
    (e : boxes v.labels ⟨j,h⟩ = u) : AtRow (line v) j u :=
  ⟨h,(vertical_at v.labels ⟨j,h⟩).trans e⟩

theorem labels : points.labels := by
  refine ⟨fun k => ⟨rfl,?_,?_⟩,fun i => ⟨rfl,?_,?_⟩,fun i k => ⟨rfl,?_,?_,?_⟩⟩
  · exact reads (L k) 0 _ (by change 0 < 2; decide) (Short.pair_exists (left k)).choose_spec.1
  · exact reads (L k) 1 _ (by change 1 < 2; decide) (Short.pair_exists (left k)).choose_spec.2
  · exact reads (R i) 0 _ (by change 0 < 2; decide) (Short.pair_exists (right i)).choose_spec.1
  · exact reads (R i) 1 _ (by change 1 < 2; decide) (Short.pair_exists (right i)).choose_spec.2
  · exact reads (T i k) 0 _ (by change 0 < 3; decide)
      (Short.triple_exists (upper_product i k) (lower_product i k)).choose_spec.1
  · exact reads (T i k) 1 _ (by change 1 < 3; decide)
      (Short.triple_exists (upper_product i k) (lower_product i k)).choose_spec.2.1
  · exact reads (T i k) 2 _ (by change 2 < 3; decide)
      (Short.triple_exists (upper_product i k) (lower_product i k)).choose_spec.2.2

end
end WeakUnits.Cells.Plane.SquareExample.Check
