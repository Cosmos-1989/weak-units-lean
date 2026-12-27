module
public import Geometry.FibreCoordinates

@[expose] public section

/-! # The cocycle identity from a lift at the final vertex of a triangle -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace Holonomy

open Pasting.Arc (atEnd Rel fibre)
variable {p : Pasting.Map X Y} {Z : Pasting.Simp} {f : Pasting.Map Z Y}

theorem start_side (s : X.obj n) {i j : Fin (n+1)} (h : i ≤ j) :
    atEnd (side s h) 0 = X.act (Arrow.pick i) s := X.comp _ _ _

theorem end_side (s : X.obj n) {i j : Fin (n+1)} (h : i ≤ j) :
    atEnd (side s h) 1 = X.act (Arrow.pick j) s := X.comp _ _ _

namespace Frames
variable (k : KanFibration p) {c : Y.components} {T : Type} (d : Frames p c T)

theorem along_side {s : Y.obj n} {v : X.obj n} (l : p.app v = s)
    {i j : Fin (n+1)} (h : i ≤ j) :
    d.action k (side s h) (d.tag (X.act (Arrow.pick j) v)) = d.tag (X.act (Arrow.pick i) v) := by
  have e : p.app (side v h) = side s h := by subst s; exact p.natural _ _
  rw [← e,← start_side v h,← end_side v h]
  exact (d.along k _).symm

theorem outside {s : Y.obj n} (w : Y.quotient.app s ≠ c) {i j : Fin (n+1)} (h : i ≤ j) :
    d.action k (side s h) = 1 := by
  apply d.external
  rw [start_side,Y.same]
  exact w

theorem triangle (s : Y.obj n) {i j l : Fin (n+1)} (a : i ≤ j) (b : j ≤ l) :
    d.action k (side s (le_trans a b)) = d.action k (side s a) * d.action k (side s b) := by
  by_cases w : Y.quotient.app s = c
  · apply Equiv.ext
    intro t
    obtain ⟨x,g,rfl⟩ := d.exists_tag ((Y.same s l).trans w) t
    obtain ⟨v,e,rfl⟩ := lift_at k s l x g
    rw [Equiv.Perm.mul_apply,d.along_side k e b,d.along_side k e a,d.along_side k e]
  rw [d.outside k w,d.outside k w,d.outside k w,one_mul]

def cocycle : Cocycle Y (Equiv.Perm T) := ⟨d.action k,@fun _ s _ _ _ a b => d.triangle k s a b⟩

end Frames

end Holonomy

end
end WeakUnits.Geometry
