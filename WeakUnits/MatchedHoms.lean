module
public import WeakUnits.DiscretizedFibre

@[expose] public section

/-! # Chains of actual endpoint pairs on both sides of discretization -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

inductive Homs (X : Space.{0} n) : (m : Nat) → Space.{0} m → Type 1
  | root : Homs X n X
  | step {m : Nat} {A : Space.{0} (m+1)} (u : Homs X (m+1) A) (a : Tuple A 1) :
      Homs X m (fibre A a)

/-- At each level the same pair in the chart determines both strict
fibres, before any passage to equivalence classes of objects. -/
inductive Matches (p : Link U X) : {m : Nat} → {V : Pre (grid m)} → {Y : Space.{0} m} →
    Boxes U m V → Homs X m Y → Link V Y → Prop
  | root : Matches p .root .root p
  | step {m : Nat} {S : Pre (grid (m+1))} {A : Space.{0} (m+1)}
      {b : Boxes U (m+1) S} {h : Homs X (m+1) A} {l : Link S A}
      (r : Matches p b h l) (a : Tuple l.row 1) :
      Matches p (.step b (l.chart.list a)) (.step h (l.list a)) (l.cut a)

variable (p : Link U X) {W : Pre (grid m)} {Z : Space.{0} m}

theorem Link.at_grid (b : Boxes U m W) :
    ∃ Z, ∃ h : Homs X m Z, ∃ l : Link W Z, Matches p b h l := by
  induction b with
  | root => exact ⟨_,.root,p,.root⟩
  | step b z ih =>
    obtain ⟨Z,h,l,r⟩ := ih
    obtain ⟨a,rfl⟩ := l.grid_onto (m := 1) z
    exact ⟨_,_,_,r.step a⟩

theorem Link.at_hom (h : Homs X m Z) :
    ∃ W, ∃ b : Boxes U m W, ∃ l : Link W Z, Matches p b h l := by
  induction h with
  | root => exact ⟨_,.root,p,.root⟩
  | step h z ih =>
    obtain ⟨W,b,l,r⟩ := ih
    obtain ⟨a,rfl⟩ := l.set_onto z
    exact ⟨_,_,_,r.step a⟩

theorem Link.grid_one {S : Pre (grid (n+1))} {A : Space.{0} (n+1)} (l : Link S A)
    {a b : Tuple l.row m} (h : l.chart.list a = l.chart.list b) : a = b :=
  funext fun i => l.chart.obj_one (congrFun h i)

theorem Link.set_one {S : Pre (grid (n+1))} {A : Space.{0} (n+1)} (l : Link S A)
    {a b : Tuple l.row m} (h : l.list a = l.list b) : a = b :=
  funext fun i => l.vertices.1 (congrFun h i)

end
end WeakUnits.Tamsamani.Fibres
