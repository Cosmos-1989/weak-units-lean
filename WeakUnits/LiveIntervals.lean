module
public import WeakUnits.GridUnique
public import WeakUnits.ThetaCollapseMaps

@[expose] public section

/-! # Detecting live intervals in families of shape maps -/
namespace WeakUnits.Theta.Collapse.Wreath
open Pasting
variable {S : Cat} {D : Support S} {X : Shape S} {I : Type} {Y : I → Shape S}

theorem hit (H : Collapse S D) {p : ∀ i, Hom X (Y i)}
    (u : Free (C := wreath S) p) (j : Fin X.len) : Nonempty (Hits p j) := by
  apply Classical.byContradiction
  intro h
  have eq := joint_le H u (a := j.val+1) (b := j.val) (ha := j.isLt)
    (hb := Nat.le_of_lt j.isLt) (fun i => Nat.le_of_not_gt fun t =>
      h ⟨⟨i,⟨⟨(p i).outer.atV _ (Nat.le_of_lt j.isLt),
        Nat.lt_of_lt_of_le t ((p i).outer.bound _ _)⟩,Nat.le_refl _,t⟩⟩⟩)
  exact Nat.not_succ_le_self _ eq

end WeakUnits.Theta.Collapse.Wreath

namespace WeakUnits.Interval
open Theta Pasting
variable {C : Type} {A B : Category C} {m n : Nat} {p : Chain A n}

theorem Chain.edge_le (R : C → Nat)
    (add : ∀ {x y z}, A.Seq x y z → R z = R x + R y)
    {i j a b} (k : Fin n) (u : i ≤ k.val) (v : k.val < j) :
    R (p.edge k) ≤ R (p.part i j a b) := by
  have l := add (p.join i k.val j u (Nat.le_of_lt v) b)
  have r := add (p.join k.val (k.val+1) j (Nat.le_succ _) v b)
  unfold edge
  omega

theorem Length.cross (L : Length A) (p : Chain A n)
    {f : Arrow m n} {i j} (u : Cross f i j) :
    L.rank (p.edge j) ≤ L.rank ((p.res f).edge i) :=
  Chain.edge_le L.rank L.add j u.1 u.2

theorem Length.ne (L : Length A) {x} (h : ¬ A.Idle x) : 0 < L.rank x :=
  Nat.pos_of_ne_zero (fun e => h ((L.zero _).mp e))

theorem Length.pos (L : Length A) {x} (h : 0 < L.rank x) : ¬ A.Idle x :=
  fun e => Nat.ne_of_gt h ((L.zero _).mpr e)

/-- A nonempty source stays nonempty after crossing a higher cell.
The numeric length is allowed to change. -/
def Persists (A B : Category C) :=
  ∀ {x y z}, A.Seq x y z → ¬ B.Idle z → ¬ B.Idle y

namespace Measure
variable (G : Measure A B)
include G

theorem upstream_pos {x y z} (h : A.Seq x y z) (g : ¬ B.Idle z) : ¬ B.Idle x :=
  G.width.pos ((G.upstream h).symm ▸ G.width.ne g)

theorem live (s : Persists A B) (h : ¬ B.Idle p.total) (i j a b) :
    ¬ B.Idle (p.part i j a b) :=
  G.upstream_pos (p.join i j n a b (Nat.le_refl _)) (s (p.cut _ _) h)

end Measure
end WeakUnits.Interval
