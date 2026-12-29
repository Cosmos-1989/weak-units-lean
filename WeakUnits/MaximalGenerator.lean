module
public import WeakUnits.ColumnWeights

@[expose] public section

/-! # Maximal generating globes and elementary wreath degeneracies -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

/-- An inert globe with no larger globular coface. -/
def Maximal (i : (theta n).hom g x) : Prop :=
  ∀ {t} (j : (theta n).hom t x), (Support.thetaSystem n).globe t →
    (Support.thetaSystem n).inert j → ∀ f, (theta n).mul f j = i →
    (Support.thetaSystem n).size t ≤ (Support.thetaSystem n).size g

theorem point_inert (f : (theta n).hom (theta n).pt x) :
    (Support.thetaSystem n).inert f := by
  cases n with
  | zero => trivial
  | succ n => rw [point_repr f]; exact vertex_inert _ _ _

theorem point_globe (n : Nat) : (Support.thetaSystem n).globe (theta n).pt :=
  (disk_class n _).mpr ⟨0,Nat.zero_le _,by cases n <;> rfl⟩

theorem empty_of_vertex {U : Shape (theta n)} {f : Hom (pt (theta n)) U}
    (h : Maximal (n := n+1) f) : U.len = 0 := by
  have bound := f.outer.bound 0 (Nat.zero_le _)
  have a : f.outer.first ≤ U.len := bound
  have no (i : Fin U.len) (b : f.outer.first = i.val ∨ f.outer.first = i.val+1) : False := by
    obtain ⟨v⟩ := (thetaClosed n).connected (theta n).pt (U.slot i)
    have m := h (edge i v) (edge_globe (point_globe n)) (edge_inert (point_inert v))
    have pos : 0 < (Support.thetaSystem (n+1)).size (susp (theta n).pt) :=
      (suspended_size _).symm ▸ Nat.zero_lt_succ _
    rcases b with l|r
    · exact Nat.not_le_of_gt pos (m (source _) ((edge_left _ _).trans (point_one l.symm)))
    exact Nat.not_le_of_gt pos (m (target _) ((edge_right _ _).trans (point_one r.symm)))
  by_cases k : f.outer.first < U.len
  · exact (no ⟨_,k⟩ (.inl rfl)).elim
  by_cases e : U.len = 0
  · exact e
  exact (no ⟨U.len-1,by omega⟩ (.inr (by dsimp; omega))).elim

theorem lower_maximal {U : Shape (theta n)} {i : Fin U.len} {f : (theta n).hom g (U.slot i)}
    (h : Maximal (n := n+1) (edge i f)) : Maximal f := by
  intro r j hr hj u e
  have l := h (edge i j) (edge_globe hr) (edge_inert hj) (up u)
    ((up_edge u i j).trans (congrArg (edge i) e))
  rw [suspended_size,suspended_size] at l
  exact Nat.le_of_succ_le_succ l

/-- Either erase a terminal column, or perform a single elementary step
in one column while leaving every other column unchanged. -/
inductive Elementary : {n : Nat} → {x y : (theta n).Obj} → (theta n).hom x y → Prop
  | outer {n : Nat} (U : Shape (theta n)) (i : Fin U.len)
      (h : (Support.thetaSystem n).size (U.slot i) = 0) :
      Elementary (n := n+1) (shorten U i)
  | inner {n m : Nat} {a b : Fin m → (theta n).Obj}
      (p : ∀ j, (theta n).hom (a j) (b j)) (i : Fin m)
      (atSlot : Elementary (n := n) (p i))
      (rest : ∀ j, j ≠ i → a j = b j ∧ HEq (p j) ((theta n).unit (a j))) :
      Elementary (n := n+1) (cols p)

structure Removes (i : (theta n).hom g x) (p : (theta n).hom x y) : Prop where
  step : Elementary p
  split : Split p
  rank : (Support.thetaSystem n).size x = (Support.thetaSystem n).size y + 1
  lost : Lowered (yo y) ((theta n).mul i p)
  only : ∀ {t} (j : (theta n).hom t x), (Support.thetaSystem n).globe t →
    (Support.thetaSystem n).inert j → Lowered (yo y) ((theta n).mul j p) → t = g ∧ HEq j i

end Quotients
end
end WeakUnits.Theta.Dimension
