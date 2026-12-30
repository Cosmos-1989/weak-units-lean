module
public import Geometry.StrictRowLimit
public import Geometry.RecursiveHomCategories
public import WeakUnits.RowEndpointUniversal

@[expose] public section

/-! # The combined endpoint map and the fibres of the strict row functor -/
namespace WeakUnits.Geometry.GlobularRows.Ends
open CategoryTheory Limits Theta Theta.Positive Cells.Native
open StrictProducts (Source obj)
open GlobularRows.Spine (level)
open Cells.Native.Globular (Arrow)
open ModelFor.Horizontal (root alongFace)
open ModelFor.Endpoints (hom name inc)
open Unital.Blocks (pick)
noncomputable section
variable {n : ℕ} {A : Cells.Layer (Cells.initial (n+1))} {W : Tower (n+1) A.next n}
    {h : 0 < n+1} (r : (Tower.step h A W).Recursive) (x y : A.X PUnit.unit)
    {T : Source n}
abbrev row (m : ℕ) : Source n := level ⟨root r⟩ m
abbrev fibre : Source n := (GlobularHoms.enriched r (by omega) PUnit.unit).hom x y
def inclusion : fibre r x y ⟶ row r 1 := inc r x y

def ends : row r 1 ⟶ obj (row r 0) (row r 0) :=
  Globular.Products.pair (alongFace (root r) (pick (0 : Fin 2)))
    (alongFace (root r) (pick (1 : Fin 2)))

def fixed : Terminal.one n ⟶ obj (row r 0) (row r 0) :=
  Globular.Products.pair (name r _ x) (name r _ y)

theorem square_iff (u : T ⟶ row r 1) (v : T ⟶ Terminal.one n) :
    u ≫ ends r = v ≫ fixed r x y ↔
      (Globular.Arrow.seq u (alongFace (root r) (pick (0 : Fin 2))) = name r T.val x ∧
       Globular.Arrow.seq u (alongFace (root r) (pick (1 : Fin 2))) = name r T.val y) := by
  let F := StrictProducts.fan (row r 0) (row r 0)
  have e : ends r ≫ F.fst = (alongFace (root r) (pick (0 : Fin 2)) : row r 1 ⟶ row r 0) :=
    (Globular.Products.projections _ _).1
  have f : ends r ≫ F.snd = (alongFace (root r) (pick (1 : Fin 2)) : row r 1 ⟶ row r 0) :=
    (Globular.Products.projections _ _).2
  have i : fixed r x y ≫ F.fst = (name r _ x : Terminal.one n ⟶ row r 0) :=
    (Globular.Products.projections _ _).1
  have j : fixed r x y ≫ F.snd = (name r _ y : Terminal.one n ⟶ row r 0) :=
    (Globular.Products.projections _ _).2
  have a : v ≫ fixed r x y ≫ F.fst = (name r _ x : T ⟶ row r 0) := by
    rw [i]
    exact ModelFor.Endpoints.name_comp r v x
  have b : v ≫ fixed r x y ≫ F.snd = (name r _ y : T ⟶ row r 0) := by
    rw [j]
    exact ModelFor.Endpoints.name_comp r v y
  constructor
  · intro p
    have c := congrArg (fun q : T ⟶ F.pt => q ≫ F.fst) p
    have d := congrArg (fun q : T ⟶ F.pt => q ≫ F.snd) p
    erw [Category.assoc,Category.assoc,a,e] at c
    erw [Category.assoc,Category.assoc,b,f] at d
    exact ⟨c,d⟩
  · rintro ⟨c,d⟩
    apply BinaryFan.IsLimit.hom_ext (StrictProducts.limitFan (row r 0) (row r 0))
    · erw [Category.assoc,Category.assoc,a,e]
      exact c
    · erw [Category.assoc,Category.assoc,b,f]
      exact d

end
end WeakUnits.Geometry.GlobularRows.Ends
