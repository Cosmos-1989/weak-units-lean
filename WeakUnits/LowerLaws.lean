module
public import WeakUnits.LowerLayers

@[expose] public section

/-! # Strict associativity, unit and middle-four laws on arbitrary histories -/
namespace WeakUnits.Rewriting
open Axis
variable {P : Rules} {Z : Three P} {d : Axis} {a b c t : Cell3 Z} {x y : Cell P}

theorem Cell3.zero_simple (h : a.count ≤ 0) : a.Discrete := by
  have e := (Cell3.zero_iff a).mp (Nat.eq_zero_of_le_zero h)
  exact e.symm ▸ Cell3.discrete_id _ _

theorem Axis.assoc_bound {n : Nat} (h : d.Fits a.src b.src) (k : d.Fits b.src c.src)
    (x : a.count ≤ n) (y : b.count ≤ n) (z : c.count ≤ n) :
    d.lower (d.lower a b) c = d.lower a (d.lower b c) := by
  induction n generalizing a b c with
  | zero => exact discrete_assoc h k (Cell3.zero_simple x) (Cell3.zero_simple y) (Cell3.zero_simple z)
  | succ n ih =>
    obtain ⟨p,u⟩ := Layer.bounded x
    obtain ⟨q,v⟩ := Layer.bounded y
    obtain ⟨r,w⟩ := Layer.bounded z
    exact Layer.same ((p.combine q h).combine r (h.left_triple k))
      (p.combine (q.combine r k) (h.right_triple k))
      (discrete_assoc (p.first_fit q h) (q.first_fit r k) p.simple q.simple r.simple)
      (ih (p.rest_fit q h) (q.rest_fit r k) u v w)

theorem Axis.assoc (h : d.Fits a.src b.src) (k : d.Fits b.src c.src) :
    d.lower (d.lower a b) c = d.lower a (d.lower b c) :=
  assoc_bound (n := a.count+b.count+c.count) h k (by omega) (by omega) (by omega)

theorem Axis.middle_bound {n : Nat} (h : vertical.Fits a.src b.src)
    (k : vertical.Fits c.src t.src)
    (x : a.count ≤ n) (y : b.count ≤ n) (z : c.count ≤ n) (w : t.count ≤ n) :
    horizontal.lower (vertical.lower a b) (vertical.lower c t) =
      vertical.lower (horizontal.lower a c) (horizontal.lower b t) := by
  induction n generalizing a b c t with
  | zero =>
    exact discrete_middle h k (Cell3.zero_simple x) (Cell3.zero_simple y)
      (Cell3.zero_simple z) (Cell3.zero_simple w)
  | succ n ih =>
    obtain ⟨p,u⟩ := Layer.bounded x
    obtain ⟨q,v⟩ := Layer.bounded y
    obtain ⟨r,f⟩ := Layer.bounded z
    obtain ⟨s,g⟩ := Layer.bounded w
    exact Layer.same ((p.combine q h).combine (r.combine s k) (hfit _ _))
      ((p.combine r (hfit _ _)).combine (q.combine s (hfit _ _)) (h.stacked k))
      (discrete_middle (p.first_fit q h) (r.first_fit s k) p.simple q.simple r.simple s.simple)
      (ih (p.rest_fit q h) (r.rest_fit s k) u v f g)

theorem Axis.middle (h : vertical.Fits a.src b.src) (k : vertical.Fits c.src t.src) :
    horizontal.lower (vertical.lower a b) (vertical.lower c t) =
      vertical.lower (horizontal.lower a c) (horizontal.lower b t) :=
  middle_bound (n := a.count+b.count+c.count+t.count) h k (by omega) (by omega) (by omega) (by omega)

namespace Axis
def leftUnit : Axis → Cell P → Cell P
  | horizontal,_ => Cell.id []
  | vertical,x => Cell.id x.src

def rightUnit : Axis → Cell P → Cell P
  | horizontal,_ => Cell.id []
  | vertical,x => Cell.id x.dst

theorem left_fit (d : Axis) (x : Cell P) : d.Fits (d.leftUnit x) x := by
  cases d
  · trivial
  · rfl

theorem right_fit (d : Axis) (x : Cell P) : d.Fits x (d.rightUnit x) := by
  cases d
  · trivial
  · rfl

theorem left_congr (d : Axis) (h : Parallel x y) : d.leftUnit x = d.leftUnit y := by
  cases d
  · rfl
  exact congrArg Cell.id h.1

theorem right_congr (d : Axis) (h : Parallel x y) : d.rightUnit x = d.rightUnit y := by
  cases d
  · rfl
  exact congrArg Cell.id h.2

theorem old_id (Z : Three P) (x : Word P) :
    (ordinary P Z.shape).fill.act (Cell.id x) = Cell.id (P := Z.enlarged) x :=
  (ordinary P Z.shape).fill.assign.extends_value.unit _

theorem simple_left (d : Axis) (u : a.Discrete) :
    d.lower (Cell3.id (d.leftUnit a.src)) a = a := by
  have m := Cell3.discrete_id Z (d.leftUnit a.src)
  apply flat_inj (h := m.product u (d.left_fit _)) (k := u)
  rw [flatten_prod (d.left_fit _) m u,flatten_id]
  cases d
  · rw [leftUnit,old_id]; exact Cell.start _
  · rw [leftUnit,old_id,← flat_src (⟨a,u⟩ : DiscreteArrow Z)]
    exact Cell.left _

theorem simple_right (d : Axis) (u : a.Discrete) :
    d.lower a (Cell3.id (d.rightUnit a.src)) = a := by
  have m := Cell3.discrete_id Z (d.rightUnit a.src)
  apply flat_inj (h := u.product m (d.right_fit _)) (k := u)
  rw [flatten_prod (d.right_fit _) u m,flatten_id]
  cases d
  · rw [rightUnit,old_id]; exact Cell.stop _
  · rw [rightUnit,old_id,← flat_dst (⟨a,u⟩ : DiscreteArrow Z)]
    exact Cell.right _

theorem units_bound (d : Axis) {n : Nat} (h : a.count ≤ n) :
    d.lower (Cell3.id (d.leftUnit a.src)) a = a ∧ d.lower a (Cell3.id (d.rightUnit a.src)) = a := by
  induction n generalizing a with
  | zero => exact ⟨d.simple_left (Cell3.zero_simple h),d.simple_right (Cell3.zero_simple h)⟩
  | succ n ih =>
    obtain ⟨p,k⟩ := Layer.bounded h
    have w := ih k
    constructor
    · apply Layer.same ((Layer.idle Z _).combine p (d.left_fit a.src)) p
      · exact (show d.lower (Cell3.id (d.leftUnit a.src)) p.head = p.head by
          rw [← p.start,d.simple_left p.simple])
      · exact (show d.lower (Cell3.id (d.leftUnit a.src)) p.tail = p.tail by
          rw [d.left_congr p.shift,w.1])
    · apply Layer.same (p.combine (Layer.idle Z _) (d.right_fit a.src)) p
      · exact (show d.lower p.head (Cell3.id (d.rightUnit a.src)) = p.head by
          rw [← p.start,d.simple_right p.simple])
      · exact (show d.lower p.tail (Cell3.id (d.rightUnit a.src)) = p.tail by
          rw [d.right_congr p.shift,w.2])

theorem left (d : Axis) (a : Cell3 Z) : d.lower (Cell3.id (d.leftUnit a.src)) a = a :=
  (d.units_bound (Nat.le_refl a.count)).1

theorem right (d : Axis) (a : Cell3 Z) : d.lower a (Cell3.id (d.rightUnit a.src)) = a :=
  (d.units_bound (Nat.le_refl a.count)).2

end Axis
end WeakUnits.Rewriting
