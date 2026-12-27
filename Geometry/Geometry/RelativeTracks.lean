module
public import Geometry.RealizedTracks

@[expose] public section

/-! # Realization preserves homotopies over a base and relative to a subspace -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace Tracks
open Prism MonoidalCategory
variable {Z : Pasting.Simp} {f g : Pasting.Map X Y} (H : Pasting.Homotopy f g)

theorem projection (p : Pasting.Map Y Z) (u : Pasting.Map X Z)
    (h : ∀ ⦃n⦄ (x : X.obj n) t, p.app (H.run x t) = u.app x)
    (x : space X) (t : I) : realize p (tracks H x t) = realize u x := by
  obtain ⟨n,s,w,rfl⟩ := simplex_surjective x
  obtain ⟨⟨i,z⟩,e⟩ := covers n (w,StdSimplex.homeomorphI.symm t)
  change (StdSimplex.map (base i) z,StdSimplex.map (tick i) z) =
    (w,StdSimplex.homeomorphI.symm t) at e
  obtain ⟨r,l⟩ := Prod.mk.inj e
  rw [at_grid H s w t _ _ _ r l,atSimplex_map,h,u.natural,
    atSimplex_act,simplexHom_operator,r,atSimplex_map]

theorem fixed (i : Pasting.Map Z X) (j : Pasting.Map Z Y)
    (h : ∀ ⦃n⦄ (x : Z.obj n) t, H.run (i.app x) t = j.app x)
    (x : space Z) (t : I) : tracks H (realize i x) t = realize j x := by
  obtain ⟨n,s,w,rfl⟩ := simplex_surjective x
  obtain ⟨⟨l,z⟩,e⟩ := covers n (w,StdSimplex.homeomorphI.symm t)
  change (StdSimplex.map (base l) z,StdSimplex.map (tick l) z) =
    (w,StdSimplex.homeomorphI.symm t) at e
  obtain ⟨r,b⟩ := Prod.mk.inj e
  rw [atSimplex_map,at_grid H _ w t _ _ _ r b,← i.natural,h,j.natural,
    atSimplex_act,simplexHom_operator,r,atSimplex_map]

end Tracks

end
end WeakUnits.Geometry
