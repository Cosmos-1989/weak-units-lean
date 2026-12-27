module
public import WeakUnits.FreeEmbeddings
public import WeakUnits.RaisedFibres

@[expose] public section

/-! # Lower arrows and their actual categories of decompositions inside the four-dimensional nerve -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Dimension Ambient CutMaps

def change₁ (x : X.Arrow₁) :
    FibreChange (N := X.nerve₁) (M := X.T) x (X.ambient₁ x) :=
  let h : Effective X.L := X.effective₁_four
  let u : Effective (lower X.L) := h.restrict (Reduction.inclusion 3)
  let v : Effective (lower (lower X.L)) := u.restrict (Reduction.inclusion 2)
  (((Ambient.change _ v x).trans (Ambient.change _ u _)).trans
    (Ambient.change _ h _)).trans (X.active₁₃.change _)

def change₂ (x : X.Arrow₂) :
    FibreChange (N := X.nerve₂) (M := X.T) x (X.ambient₂ x) :=
  let h : Effective X.H := X.effective₂_four
  let u : Effective (lower X.H) := h.restrict (Reduction.inclusion 3)
  ((Ambient.change _ u x).trans (Ambient.change _ h _)).trans (X.active₃.change _)

def change₃ (x : X.Arrow₃) :
    FibreChange (N := X.nerve₃) (M := X.T) x (X.ambient₃ x) :=
  Ambient.change _ X.effective₃_four x

theorem ambient_rigid₁ (x : X.Arrow₁) : Fibre.Rigid X.T (X.ambient₁ x) :=
  (X.change₁ x).rigid (X.rigid₁ x)

theorem ambient_rigid₂ (x : X.Arrow₂) : Fibre.Rigid X.T (X.ambient₂ x) :=
  (X.change₂ x).rigid (X.rigid₂ x)

theorem ambient_rigid₃ (x : X.Arrow₃) : Fibre.Rigid X.T (X.ambient₃ x) :=
  (X.change₃ x).rigid (X.rigid₃ x)

theorem principal₁ (x : X.Arrow₁) :
    total (X := X.T) (x := disk₁) (X.k.app (X.m.app x)) = X.ambient₁ x := by
  refine (ActiveEmbedding.total_eq (m := X.m.seq X.k) (x := disk₁) x).trans ?_
  apply congrArg (fun z => X.k.app (X.m.app z))
  refine (total_raise X.L (x := (inc 2).obj ((inc 1).obj (topGlobe 1).obj)) x).trans ?_
  exact congrArg (raise X.L) (total_raise (lower X.L) (x := (inc 1).obj (topGlobe 1).obj) x)

theorem principal₂ (x : X.Arrow₂) :
    total (X := X.T) (x := disk₂) (X.k.app x) = X.ambient₂ x :=
  (ActiveEmbedding.total_eq (m := X.k) (x := disk₂) x).trans
    (congrArg X.k.app (total_raise X.H (x := (inc 2).obj (topGlobe 2).obj) x))

theorem principal₃ (x : X.Arrow₃) :
    total (X := X.T) (x := disk₃) x = X.ambient₃ x := rfl

end FreeTower

end
end WeakUnits.Rewriting
