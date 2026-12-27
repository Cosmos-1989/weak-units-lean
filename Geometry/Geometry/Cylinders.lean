module
public import Geometry.Diagrams
public import WeakUnits.SimplicialHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

@[expose] public section

/-! # Compatibility with the Mathlib simplicial cylinder -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open MonoidalCategory SSet
variable {X Y : Pasting.Simp} {f g : Pasting.Map X Y}

/-- A combinatorial cylinder is the product with the standard 1-simplex. -/
def prism (H : Pasting.Homotopy f g) : diagram X ⊗ Δ[1] ⟶ diagram Y where
  app _ := ↾fun z => H.run z.1 (operator (stdSimplex.objEquiv z.2))
  naturality a b u := by
    ext z
    exact H.natural (operator u.unop) z.1 (operator (stdSimplex.objEquiv z.2))

def homotopy (H : Pasting.Homotopy f g) : SSet.Homotopy (arrow f) (arrow g) := by
  refine ⟨prism H,?_,?_,?_⟩
  · ext n x
    exact H.start x
  · ext n x
    exact H.finish x
  · ext _ x
    exact False.elim x.1.property

def readHomotopy (H : SSet.Homotopy (arrow f) (arrow g)) : Pasting.Homotopy f g where
  run {n} x t := H.h.app (op ⦋n⦌) (x, stdSimplex.objEquiv.symm (simplexHom t))
  natural {m n} u x t := by
    let w : (diagram X ⊗ Δ[1]) _⦋n⦌ := (x, stdSimplex.objEquiv.symm (simplexHom t))
    exact ConcreteCategory.congr_hom (H.h.naturality (simplexHom u).op) w
  start {n} x := ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋n⦌)) x
  finish {n} x := ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋n⦌)) x

theorem homotopy_iff : Nonempty (Pasting.Homotopy f g) ↔
    Nonempty (SSet.Homotopy (arrow f) (arrow g)) :=
  ⟨Nonempty.map homotopy,Nonempty.map readHomotopy⟩

end
end WeakUnits.Geometry
