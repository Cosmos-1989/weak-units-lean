module
public import Geometry.ExactTupleTest

@[expose] public section

/-! # Comparison at each actual boundary and each induced arrow -/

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

open Theta.Direct.Grid (restrictGrid toSets extendGrid)
open Theta.Positive.Rect.Direct (models)
open Tamsamani.Fibres (atModel)
open Multi (TopHoms)

theorem grid_top (U : (models n).Obj) : TopHoms U.val :=
  ((Multi.truncated_iff _).mp (Theta.Direct.Grid.member.mp U.property)).2

variable {p : Bridge P U} {r : Bridge Q V} {a : Link U X} {b : Link V Y}
    {f : Tamsamani.Hom X Y} (s : Square p r)

theorem at_boundary (u : Globes P 0 K) (d : At s a b f u) (k : TopHoms U) (t : TopHoms V) :
    Exact (s.descend u).square d.left d.right d.map :=
  exact_top _ d.arrow (Tamsamani.Fibres.on_grid (p.restrict u).boxes p.folded k).2
    (Tamsamani.Fibres.on_grid (r.restrict (s.descend u).bound).boxes r.folded t).2

theorem theta_arrow {P Q : (Theta.Direct.spaces n).Obj} (v : (Theta.Direct.spaces n).Hom P Q)
    (u : Globes P.val 0 K) :
    let s := thetaSquare (X := P) (Y := Q) v
    ∃ d : At s (atModel ((restrictGrid n).obj P)) (atModel ((restrictGrid n).obj Q))
        ((toSets n).map v) u,
      Exact (s.descend u).square d.left d.right d.map ∧
      ((Theta.Direct.spaces n).weak v → Function.Bijective (d.map.app (p := ()) (k := 0))) := by
  obtain ⟨d⟩ := at_theta (P := P) (Q := Q) v u
  have h := at_boundary _ u d (grid_top _) (grid_top _)
  exact ⟨d,h,fun w => h.discrete.mp (d.original.preserves ((toSets n).weak v w))⟩

theorem complete_arrow {U V : (models n).Obj} (v : (models n).Hom U V)
    (u : Globes ((extendGrid n).obj U).val 0 K) :
    let s := gridSquare (U := U) (V := V) v
    ∃ d : At s (atModel U) (atModel V) ((Theta.Direct.Grid.components n).map v) u,
      Exact (s.descend u).square d.left d.right d.map ∧
      ((models n).weak v → Function.Bijective (d.map.app (p := ()) (k := 0))) := by
  obtain ⟨d⟩ := at_complete (U := U) (V := V) v u
  have h := at_boundary _ u d (grid_top U) (grid_top V)
  exact ⟨d,h,fun w => h.discrete.mp (d.original.preserves ((Theta.Direct.Grid.components n).weak v w))⟩

end
end WeakUnits.Geometry.DiscreteBoundary
