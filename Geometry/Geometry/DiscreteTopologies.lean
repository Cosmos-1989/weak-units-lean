module
public import WeakUnits.DiscreteNaturality
public import Geometry.GridFibreNaturality
public import Geometry.RealizedComponents

@[expose] public section

/-! # Path components over a fixed boundary are the discrete Tamsamani top cells -/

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

def cells (A : Tamsamani.Space.{0} 0) : TopCat := @TopCat.of (Obj A) ⊥

instance (A : Tamsamani.Space.{0} 0) : DiscreteTopology (cells A) := ⟨rfl⟩

variable (l : Link S A)

/-- The quotient topology on components agrees with the discrete
topology on the actual set of cells, including for the empty fibre. -/
def coordinates : cells A ≃ₜ ComponentsOfSpace.labels (S.obj ()) where
  toEquiv := Equiv.ofBijective l.component l.component_bijective
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

def on_grid : ZerothHomotopy (space (S.obj ())) ≃ₜ cells A :=
  (homeomorphism (S.obj ())).trans (coordinates l).symm

theorem read (x : ZerothHomotopy (space (S.obj ()))) :
    l.component (on_grid l x) = homeomorphism _ x :=
  (coordinates l).apply_symm_apply _

theorem vertex_cell (x : (S.obj ()).obj 0) :
    on_grid l (.mk (vertex _ x)) = l.cell x :=
  l.component_bijective.1 ((read l _).trans ((at_vertex x).trans (l.class_cell x).symm))

theorem natural {l : Link S A} {r : Link T B} {q : Transform S T} {g : Tamsamani.Hom A B}
    (d : Arrow l r q g) (x : ZerothHomotopy (space (S.obj ()))) :
    on_grid r (Based.components (realize (q.val ())).hom x) =
      g.app (on_grid l x) := by
  apply r.component_bijective.1
  exact (read r _).trans ((ComponentsOfSpace.natural _ _).trans
    ((congrArg (q.val ()).components (read l x).symm).trans (d.classes _).symm))

end
end WeakUnits.Geometry.DiscreteBoundary
