module
public import Geometry.TaggedTransport

@[expose] public section

/-! # The vertex labels of a Kan fibration give a continuous map into the associated covering -/
namespace WeakUnits.Geometry.Holonomy
open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval
open Pasting
open Pasting.Arc (atEnd)
noncomputable section
namespace Frames
open Tagged
variable {T : Type} {m n : ℕ} {X Y : Pasting.Simp} {p : Pasting.Map X Y}
  (k : KanFibration p) {c : Y.components} (d : Frames p c T)

def tagged (s : X.obj n) : C(Point n,Bundle T) where
  toFun w := send (chart ((d.cocycle k).potentials (p.app s)) w,
    ⟨d.tag (X.act (Arrow.pick 0) s)⟩)
  continuous_toFun := quotient.continuous.comp ((chart _).continuous.prodMk continuous_const)

theorem tagged_restrict (s : X.obj n) (a : Arrow m n) (w : Point m) :
    d.tagged k s (StdSimplex.map (simplexHom a) w) = d.tagged k (X.act a s) w := by
  let g := (d.cocycle k).potentials (p.app s) (simplexHom a 0)
  have e : g (d.tag (X.act (Arrow.pick 0) (X.act a s))) =
      d.tag (X.act (Arrow.pick 0) s) := by
    rw [X.comp]
    exact d.along_side k (p := p) (s := p.app s) (v := s) rfl (Fin.zero_le (simplexHom a 0))
  change send (chart _ _,⟨_⟩) = send (chart _ _,⟨_⟩)
  rw [chart_map,funext ((d.cocycle k).change_origin (p.app s) a),translate,p.natural,← e]
  exact quotient.map_smul g (e := (_,⟨d.tag (X.act (Arrow.pick 0) (X.act a s))⟩))

def family : Pasting.Map X (singular (TopCat.of (Bundle T))) where
  app s := ((TopCat.of (Bundle T)).toSSetObjEquiv _).symm (d.tagged k s)
  natural a s := by
    apply ((TopCat.of (Bundle T)).toSSetObjEquiv _).injective
    ext w
    exact (d.tagged_restrict k s a w).symm

def coordinates := (adj _ _ (d.family k)).hom

theorem formula (s : X.obj n) (w : Point n) :
    d.coordinates k (atSimplex X s w) = d.tagged k s w :=
  atSimplex_adj (d.family k) s w

end Frames
end
end WeakUnits.Geometry.Holonomy
