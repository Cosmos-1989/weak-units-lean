module
public import WeakUnits.SquareDivisions
public import WeakUnits.NerveHomology

@[expose] public section

/-! # A nonzero integral cycle in the complete nerve of proper divisions -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

open Panel Short Pasting Pasting.Integral

def cost (a b : Vertex) : Int :=
  if a.shape.outer.len = 2 ∧ b.shape.outer.len = 3 ∧ initialArea a = 2 ∧ finalArea b = 3
  then 1 else 0

theorem idle (a : Vertex) : cost a a = 0 := by
  unfold cost
  split
  · omega
  rfl

def cocycle : Cocycle (Bar.nerve category) :=
  nerveCocycle category cost (by
    intro x y z f g
    rcases flat f.down g.down with rfl|rfl
    · rw (config := {transparency := .default}) [idle,Int.zero_add]
    rw (config := {transparency := .default}) [idle,Int.add_zero])

def segment (i k : Bool) : Integral.Sum ((Bar.nerve category).obj 1) :=
  .add (.gen (edge (fromL i k))) (.neg (.gen (edge (fromR i k))))

theorem ends_segment (i k : Bool) (f : (Bar.nerve category).obj 0 → Int) :
    Integral.Sum.eval (d₀ (Bar.nerve category) f) (segment i k) =
      f (Bar.String.const (R i) 0) - f (Bar.String.const (L k) 0) := by
  change d₀ (Bar.nerve category) f (edge (fromL i k)) +
    -d₀ (Bar.nerve category) f (edge (fromR i k)) = _
  rw [boundary_edge f (fromL i k),boundary_edge f (fromR i k)]
  omega

def loop : Cycle (Bar.nerve category) where
  chain := .add (.add (segment false false) (.neg (segment false true)))
    (.add (segment true true) (.neg (segment true false)))
  closed f := by
    simp only [Integral.Sum.eval,ends_segment]
    omega

theorem cost_l (i k : Bool) :
    cost (L k) (T i k) = if i = false ∧ k = false then 1 else 0 := by
  have a : (L k).shape.outer.len = 2 := rfl
  have b : (T i k).shape.outer.len = 3 := rfl
  rw [cost,a,b,left_area,last_area]
  cases i <;> cases k <;> decide

theorem cost_r (i k : Bool) : cost (R i) (T i k) = 0 := by
  rw [cost,right_area]
  split
  · split at * <;> omega
  rfl

theorem period_segment (i k : Bool) :
    Integral.Sum.eval cocycle.value (segment i k) = if i = false ∧ k = false then 1 else 0 := by
  change cost (L k) (T i k) + -cost (R i) (T i k) = _
  rw [cost_l,cost_r,Int.neg_zero,Int.add_zero]

theorem period : cocycle.pair (cls loop) = 1 := by
  rw [Cocycle.of_class]
  simp only [loop,Integral.Sum.eval,period_segment]
  decide

theorem nonzero : cls loop ≠ 0 :=
  cocycle.detects (by rw [period]; decide)

end
end WeakUnits.Cells.Plane.SquareExample
