module
public import Geometry.ChosenTopCells

@[expose] public section

/-! # Detection of weak equivalences by the map between the actual cell sets -/

namespace WeakUnits.Geometry.DiscreteBoundary
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Direct.Grid.Fibres
open Tamsamani.Fibres
open Tamsamani.Recursive.Essential (Obj DK)
open ComponentsOfSpace (homeomorphism at_vertex)
variable {n m : ℕ} {P Q : Pre (theta n)} {U V : Pre (product n)}
  {X Y : Tamsamani.Space.{0} n}
  {S T : Pre (product 0)} {A B : Tamsamani.Space.{0} 0}
  {K L : Pre (theta 0)}

open Function (Bijective)
open RecognitionTest.LabelMap (weakHomotopy)

theorem square_iff {E F G H : Type} {f : E → F} {g : G → H} {u : E → G} {v : F → H}
    (e : ∀ i, v (f i) = g (u i)) (a : Bijective u) (b : Bijective v) :
    Bijective f ↔ Bijective g := by
  have h : v ∘ f = g ∘ u := funext e
  rw [← Bijective.of_comp_iff' b f,h,Bijective.of_comp_iff _ a]

theorem on_zero {M N : Pasting.Simp} (v : Pasting.Map M N)
    (i : ZerothHomotopy (space M) ≃ₜ cells A) (j : ZerothHomotopy (space N) ≃ₜ cells B)
    (g : Tamsamani.Hom A B) (e : ∀ x, j (Based.components (realize v).hom x) = g.app (i x))
    (k : Pasting.Truncated M) (t : Pasting.Truncated N) :
    let h := g.app (p := Tamsamani.zero 0) (k := 0)
    (Pasting.HEquiv v ↔ Bijective h) ∧
    (RealizedEquivalence v ↔ Bijective h) ∧
    (weakHomotopy (realize v).hom ↔ Bijective h) := by
  have a := square_iff (u := i) (v := j) (g := g.app (p := Tamsamani.zero 0) (k := 0))
    (f := Based.components (realize v).hom) e i.bijective j.bijective
  have b := square_iff (u := homeomorphism M) (v := homeomorphism N)
    (f := Based.components (realize v).hom) (g := v.components)
    (ComponentsOfSpace.natural v) (homeomorphism M).bijective (homeomorphism N).bijective
  have c (w : Bijective (g.app (p := Tamsamani.zero 0) (k := 0))) : Pasting.HEquiv v := by
    have u := b.mp (a.mpr w)
    exact Tamsamani.Coordinates.recognizes_zero v k t u.1 u.2
  exact ⟨⟨fun w => a.mp (GridBoundary.all_groups w).2.1,c⟩,
    ⟨fun w => a.mp (RecognitionTest.LabelMap.weak_of_equivalence _ w).1,
      fun w => of_hequiv (c w)⟩,⟨fun w => a.mp w.1,fun w => (GridBoundary.all_groups (c w)).2⟩⟩

end
end WeakUnits.Geometry.DiscreteBoundary
