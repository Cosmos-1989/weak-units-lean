module
public import WeakUnits.Slices
public import WeakUnits.PlaneRecovery

@[expose] public section

/-! # Uniqueness of refinement at two lower levels -/
namespace WeakUnits.Interval.Stack.Label
open Theta Pasting
variable {C : Type} {A B : Category C} {T : Stack A B} {X Y : Board}
    (G : Grid A B) {p : Label T Y} {f g : Hom X Y}

theorem active_pick (T : Stack A B) {f : Hom X Y} (u : (Support.thetaSystem 2).active f)
    {i j} (a : Cross f.outer i j) :
    Support.Ordinal.Active (Hom.outer (T.enriched.pick f i j)) := by
  rw [T.enriched.picked f a]
  exact (u.2 i j a).1

include G in
theorem equal_slice (u : (Support.thetaSystem 2).active f)
    (v : (Support.thetaSystem 2).active g) (e : p.pull f = p.pull g)
    (eo : f.outer = g.outer) {i j} (m : Cross f.outer i j)
    (l : Nat) (b : l ≤ Shape.len (X.slot i)) :
    (p.slice (T.enriched.pick f i) 0 l (Nat.zero_le _) b).edge j =
      (p.slice (T.enriched.pick g i) 0 l (Nat.zero_le _) b).edge j := by
  have h := congrArg (fun q : Label T X => (q.string i).part 0 l (Nat.zero_le _) b) e
  dsimp only at h
  rw [slice_outer,slice_outer,← eo] at h
  simp only [Chain.edge,Chain.res] at h
  exact G.width.recover G.rigid h (fun t a b =>
    (p.first_slice _ G _ _ _ (active_pick _ (i := i) (j := t) u ⟨a,b⟩)).trans
      (p.first_slice _ G _ _ _ (active_pick _ (i := i) (j := t) v (by rw [← eo]; exact ⟨a,b⟩))).symm) j m.1 m.2

include G in
theorem unique (a : p.base.Positive) (b : ∀ j, (p.string j).Positive)
    (u : (Support.thetaSystem 2).active f) (v : (Support.thetaSystem 2).active g)
    (e : p.pull f = p.pull g) : f = g := by
  have eo := G.width.active_unique a u.1 v.1
    ((p.res_base u).symm.trans ((congrArg base e).trans (p.res_base v)))
  apply Hom.ext eo
  intro i j h k
  apply OrdinalShape.ext
  apply Arrow.ext
  intro l hl
  have t := equal_slice G u v e eo h l hl
  rw [slice_edge,slice_edge,T.enriched.picked f h,T.enriched.picked g k,
    Length.first (u.2 i j h).1,Length.first (v.2 i j k).1] at t
  exact G.height.position (b j) _ _ (congrArg G.height.rank t)

end WeakUnits.Interval.Stack.Label

namespace WeakUnits.Rewriting
open Interval
variable {P : Rules}

noncomputable def planeGrid (P : Rules) : Grid (free P).vertical (free P).row where
  width := planeWidth P
  height := planeLength P
  rigid h k := fun r => Cell.tensor_inj r (h.2.trans k.2.symm)
  upstream h := congrArg List.length h.src.symm
  across := by
    rintro a b _ ⟨_,rfl⟩
    exact Cell.count_tensor _ _

noncomputable def spaceGrid (Z : Three P) : Grid (strict Z).high.vertical (strict Z).high.row where
  width := spaceWidth Z
  height := spaceLength Z
  rigid := by
    intro a b c d e h k g
    have eq := h.2.trans k.2.symm
    have t := (Axis.src_lower (d := .horizontal) (a := a) (b := b) trivial).symm.trans
      ((congrArg Cell3.src eq).trans (Axis.src_lower (d := .horizontal) (a := c) (b := d) trivial))
    have r := Cell.tensor_inj (a := Cell3.src a) (b := Cell3.src b)
      (c := Cell3.src c) (f := Cell3.src d) g t
    exact Axis.lower_inj (d := .horizontal) trivial r.1 r.2 eq
  upstream h := congrArg List.length h.src.symm
  across := by
    rintro a b _ ⟨_,rfl⟩
    exact (congrArg Cell.count (Axis.src_lower (a := a) (b := b) (d := .horizontal) trivial)).trans
      (Cell.count_tensor _ _)

end WeakUnits.Rewriting
