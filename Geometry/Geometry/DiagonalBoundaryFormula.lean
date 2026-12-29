module
public import Geometry.DiagonalSquareRelations

@[expose] public section

/-! # Computing the four sides of the diagonal square by restriction -/
namespace WeakUnits.Geometry.Localization.VertexTracks
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Ordinary (Relative RelFun)
open Bisimplicial.Ho (horizontal asEdge rawObject)
open Rectangular (hor diag embed vertical)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk homMk_comp_homMk)
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1}

variable {K : SSet.{1}} {a b c d a' b' c' d' : K _⦋0⦌}

theorem move_square {f : K.Edge a b} {g : K.Edge b d} {r : K.Edge a c} {s : K.Edge c d}
    {f' : K.Edge a' b'} {g' : K.Edge b' d'} {r' : K.Edge a' c'} {s' : K.Edge c' d'}
    (h : homMk f ≫ homMk g = homMk r ≫ homMk s)
    (u : f.edge = f'.edge) (v : g.edge = g'.edge) (w : r.edge = r'.edge) (t : s.edge = s'.edge) :
    homMk f' ≫ homMk g' = homMk r' ≫ homMk s' := by
  have a₀ : a = a' := f.src_eq.symm.trans ((congrArg (K.δ 1) u).trans f'.src_eq)
  have b₀ : b = b' := f.tgt_eq.symm.trans ((congrArg (K.δ 0) u).trans f'.tgt_eq)
  have c₀ : c = c' := r.tgt_eq.symm.trans ((congrArg (K.δ 0) w).trans r'.tgt_eq)
  have d₀ : d = d' := g.tgt_eq.symm.trans ((congrArg (K.δ 0) v).trans g'.tgt_eq)
  subst a' b' c' d'
  obtain rfl := Edge.ext (e := f) (e' := f') u
  obtain rfl := Edge.ext (e := g) (e' := g') v
  obtain rfl := Edge.ext (e := r) (e' := r') w
  obtain rfl := Edge.ext (e := s) (e' := s') t
  exact h

def acrossRow (X : Space.{1} 1) (z : X.pt MG.edge 0) : (diag X) _⦋1⦌ :=
  (embed X).app _ z

theorem row_edge (z : X.pt MG.edge 1) (i : Fin 2) :
    (row (X := X) z i).edge =
      acrossRow X (X.res (hor (Delta.ident 1)) (Delta.point i) z) :=
  ULift.ext (X.comp (hor (Delta.ident 1)) (hor (Delta.ident 1))
    (Delta.drop 1) (Delta.point i) z).symm

theorem col_edge (z : X.pt MG.edge 1) (i : Fin 2) :
    (col (X := X) z i).edge =
      vertical (A := X) (X.res (hor (Delta.point i)) (Delta.ident 1) z) :=
  ULift.ext (X.comp (hor (Delta.drop 1)) (hor (Delta.point i))
    (Delta.ident 1) (Delta.ident 1) z).symm

end
end WeakUnits.Geometry.Localization.VertexTracks
