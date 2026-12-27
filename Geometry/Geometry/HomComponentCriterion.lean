module
public import Geometry.TopologicalHoms
public import WeakUnits.FiniteMapping

@[expose] public section

/-! # Detection of Dwyer–Kan equivalences by topological cell components -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

open Outer (CompleteSegal ob)
open Outer.DK (points onHom)
open Rect.Multi (Top)
open Realization (Pointwise)

namespace CellsTest

/-- At an inner step every path component of the object space must be
met. The next maps are on hom objects over each specified pair of
source vertices. At the final step the component map is bijective. -/
def detects {n : ℕ} {X Y : Pre (theta n)} (f : Transform X Y) : Prop :=
  match n, X, Y, f with
  | 0, _, _, f => Function.Bijective (induced (f.val ()))
  | n+1, X, _, f => Function.Surjective (induced (points (C := theta n) f)) ∧
      ∀ a b : (ob (C := theta n) X).obj 0, detects (n := n) (onHom f a b)

theorem iff_pointwise {n : ℕ} {X Y : Pre (theta n)} (f : Transform X Y)
    (k : CompleteSegal X) (l : CompleteSegal Y) (u : Top X) (v : Top Y) :
    detects f ↔ Pointwise f := by
  induction n with
  | zero =>
    constructor
    · intro h t
      obtain rfl : t = () := Subsingleton.elim (α := Unit) _ _
      exact (zero_test (f.val ()) u v).mpr h
    exact fun h => (zero_test (f.val ()) u v).mp (h ())
  | succ n ih =>
    rw [Outer.DK.criterion f k l]
    exact and_congr (onto_vertices (points f)) (forall_congr' fun a =>
      forall_congr' fun b => ih (onHom f a b) (k.hom a b) (l.hom _ _)
        (u.homs k a b) (v.homs l _ _))

theorem properties {n : ℕ} {X Y : Pre (theta n)} (f : Transform X Y)
    (k : CompleteSegal X) (l : CompleteSegal Y) (u : Top X) (v : Top Y)
    (h : detects f) (x) : RealizedEquivalence (f.val x) :=
  of_hequiv ((iff_pointwise f k l u v).mp h x)

open Cells.Native.Globular

theorem criterion {n : ℕ} {X Y : Model n} (p : Arrow X Y) :
    p.read.DK ↔ detects p.send :=
  p.criterion.symm.trans (iff_pointwise p.send (X.val.complete _) (Y.val.complete _)
    (top X) (top Y)).symm

end CellsTest

end
end WeakUnits.Geometry
