module
public import Geometry.DiscreteTopologies

@[expose] public section

/-! # The classification of top cells is natural on realized Θ fibres -/

namespace WeakUnits.Geometry.DiscreteBoundary
open CategoryTheory Opposite Convexity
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

variable (j : Bridge K S) (l : Link S A)

def on_theta : ZerothHomotopy (space (K.obj ())) ≃ₜ cells A :=
  (Based.componentIso (Geometry.equivalence
    (Pasting.KanTest.of_equiv (j.equiv ())))).trans (on_grid l)

theorem via_grid (x : ZerothHomotopy (space (K.obj ()))) :
    on_theta j l x =
      on_grid l (Based.components (realize (j.map.val ())).hom x) := rfl

theorem labelled (x : (K.obj ()).obj 0) :
    on_theta j l (.mk (vertex _ x)) = label j l x := by
  refine Eq.trans ?_ (vertex_cell l ((j.map.val ()).app x))
  exact congrArg (fun w => on_grid l (.mk w))
    (atSimplex_map (j.map.val ()) x (StdSimplex.single 0))

theorem theta_natural {j : Bridge K S} {l : Link S A} {k : Bridge L T} {r : Link T B}
    {g : Tamsamani.Hom A B} (s : Square j k) (d : Arrow l r s.right g)
    (x : ZerothHomotopy (space (K.obj ()))) :
    on_theta k r (Based.components (realize (s.left.val ())).hom x) =
      g.app (on_theta j l x) := by
  have e : (s.left.val ()).thenMap (k.map.val ()) =
      (j.map.val ()).thenMap (s.right.val ()) :=
    Pasting.Map.ext fun z => (s.component () z).symm
  exact (congrArg (on_grid r) ((GridBoundary.of_square e).components x)).trans
    (natural d _)

theorem joined (x y : (K.obj ()).obj 0) :
    label j l x = label j l y ↔ Joined (vertex _ x) (vertex _ y) :=
  (label_iff j l x y).trans ComponentsOfSpace.joined_iff.symm

end
end WeakUnits.Geometry.DiscreteBoundary
