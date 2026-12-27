module
public import Geometry.SimplexCover

@[expose] public section

/-! # Pointwise evaluation of a realized simplicial homotopy -/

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

def panels : diagram X ⊗ Δ[1] ⟶ TopCat.toSSet.obj (space Y) :=
  prism H ≫ targetEquiv _ _ (universal Y)

def tracks : C(space X,C(I,space Y)) :=
  (adj X (pathsIn (space Y)) (extract (intoPaths (panels H)))).hom

theorem at_point (s : X.obj n) (w : Point n) (t : I) :
    tracks H (atSimplex X s w) t =
      assemble (evaluate (panels H) s) (w,StdSimplex.homeomorphI.symm t) :=
  congrArg (fun p : C(I,space Y) => p t)
    (atSimplex_adj (B := pathsIn (space Y)) (extract (intoPaths (panels H))) s w)

theorem at_grid (s : X.obj n) (w : Point n) (t : I)
    (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋m⦌ ⟶ ⦋1⦌) (q : Point m)
    (u : StdSimplex.map a q = w) (v : StdSimplex.map b q = StdSimplex.homeomorphI.symm t) :
    tracks H (atSimplex X s w) t =
      atSimplex Y (H.run (X.act (operator a) s) (operator b)) q := by
  rw [at_point,← u,← v,assembly]
  rfl

theorem at_end (s : X.obj n) (w : Point n) (t : I) (i : Fin 2)
    (e : StdSimplex.homeomorphI.symm t = StdSimplex.single i) :
    tracks H (atSimplex X s w) t = atSimplex Y (H.run s (Cylinder.const i n)) w := by
  rw [at_point]
  exact endpoint (panels H) s w t i e

def homotopy : ContinuousMap.Homotopy (realize f).hom (realize g).hom where
  toFun a := tracks H a.2 a.1
  continuous_toFun := by fun_prop
  map_zero_left x := by
    obtain ⟨_,s,w,rfl⟩ := simplex_surjective x
    exact (at_end H s w 0 0 StdSimplex.homeomorphI_symm_zero).trans
      ((congrArg (fun y => atSimplex Y y w) (H.start s)).trans (atSimplex_map f s w).symm)
  map_one_left x := by
    obtain ⟨_,s,w,rfl⟩ := simplex_surjective x
    exact (at_end H s w 1 1 StdSimplex.homeomorphI_symm_one).trans
      ((congrArg (fun y => atSimplex Y y w) (H.finish s)).trans (atSimplex_map g s w).symm)

end Tracks

end
end WeakUnits.Geometry
