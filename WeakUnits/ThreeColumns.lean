module
public import WeakUnits.ThetaTower
public import WeakUnits.GlobularTest

@[expose] public section

/-! # A test for full two-cells internal to the Theta site -/
namespace WeakUnits.Theta.GlobularTest
open Pasting Site
variable {C D : Cat} {S : Support C} {R : Support D}
def columnRow (x : C.Obj) (m : Nat) : Shape C := ⟨m,fun _ => x⟩

/-- The total and middle restrictions of a row of three identical
columns. Both use identity maps inside each crossed column. -/
structure ThreeColumns (w : Coordinates S R) (x : C.Obj) where
  total : D.hom (w.form (columnRow x 1)) (w.form (columnRow x 3))
  middle : D.hom (w.form (columnRow x 1)) (w.form (columnRow x 3))
  first : (w.read total).outer.first = 0
  last : (w.read total).outer.last = 3
  position : ∀ i h, (w.read middle).outer.atV i h = i+1
  same : ∀ i j h, (w.read total).inner i j h = C.unit x
  sameMid : ∀ i j h, (w.read middle).inner i j h = C.unit x

/-- The two-cell has at least one box, and a middle column that lies
in the one-skeleton already lies in the zero-skeleton. -/
def ThreeColumns.Full {w : Coordinates S R} {x : C.Obj} (d : ThreeColumns w x)
    {O L H : SetPre D} (l : NatMap O L) (m : NatMap L H)
    (p : H.obj (w.form (columnRow x 1))) : Prop :=
  (¬ ∃ t, m.app t = p) ∧
    ∀ u, H.res d.total u = p → ∀ t, m.app t = H.res d.middle u → ∃ b, l.app b = t

noncomputable def columns (n) (x : (theta n).Obj) : ThreeColumns (coordinates n) x where
  total := (show Hom (columnRow x 1) (columnRow x 3) from
    ⟨⟨fun i _ => 3*i,fun i h => show 3*i ≤ 3 from Nat.mul_le_mul_left 3 (show i ≤ 1 from h),fun i j _ _ h => by omega⟩,
      fun _ _ _ => (theta n).unit x⟩)
  middle := (show Hom (columnRow x 1) (columnRow x 3) from
    ⟨⟨fun i _ => i+1,fun i h => Nat.le_trans (Nat.succ_le_succ h) (show 2 ≤ 3 by decide),fun _ _ _ _ h => Nat.succ_le_succ h⟩,
      fun _ _ _ => (theta n).unit x⟩)
  first := rfl
  last := rfl
  position _ _ := rfl
  same _ _ _ := rfl
  sameMid _ _ _ := rfl

end WeakUnits.Theta.GlobularTest
