module
public import Geometry.InvertibleTransport
public import Geometry.NamedIntervals

@[expose] public section

/-! # Transposition of diagrams, parameters and interval homotopies -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

open SimplicialHo

open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)

theorem IsoEdge.map {a : X _⦋1⦌} (h : IsoEdge (X := X) a) (f : X ⟶ Y) :
    IsoEdge (X := Y) (f.app _ a) := by
  apply (isIso_iff ((edgeOf (X := X) a).map f)).mp
  rw [← mapHomotopyCategory_map_homMk]
  let _ : IsIso (homMk (edgeOf (X := X) a)) := h
  exact (mapHomotopyCategory f).map_isIso (homMk (edgeOf (X := X) a))

theorem isoEdge_id (x : X _⦋0⦌) : IsoEdge (X := X) (X.σ 0 x) := by
  apply (isIso_iff (Edge.id x)).mp
  rw [HomotopyCategory.homMk_id]
  infer_instance

theorem related_iff_isoEdge {f g : X ⟶ Y} (h : Related f g) (z : X _⦋1⦌) :
    IsoEdge (X := Y) (f.app _ z) ↔ IsoEdge (X := Y) (g.app _ z) := by
  obtain ⟨e⟩ := h.iso
  have a := NatIso.isIso_map_iff e (homMk (edgeOf (X := X) z))
  rw [mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk] at a
  exact (isIso_iff ((edgeOf (X := X) z).map f)).symm.trans
    (a.trans (isIso_iff ((edgeOf (X := X) z).map g)))

def transpose (f : X ⊗ Y ⟶ Z) : X ⟶ diagrams Y Z :=
  curry ((β_ Y X).hom ≫ f)

def untranspose (f : X ⟶ diagrams Y Z) : X ⊗ Y ⟶ Z :=
  (β_ X Y).hom ≫ uncurry f

theorem transpose_back (f : X ⟶ diagrams Y Z) : transpose (untranspose f) = f := by
  unfold transpose untranspose
  rw [← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,curry_uncurry]

theorem untranspose_back (f : X ⊗ Y ⟶ Z) : untranspose (transpose f) = f := by
  unfold untranspose transpose
  rw [uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp]

theorem transpose_pre (f : X ⊗ Y ⟶ Z) (i : W ⟶ X) :
    transpose (i ▷ Y ≫ f) = i ≫ transpose f := by
  unfold transpose
  rw [← curry_natural_left]
  rfl

theorem transpose_restrict (f : X ⊗ Y ⟶ Z) (i : W ⟶ Y) :
    transpose (X ◁ i ≫ f) = transpose f ≫ (pre i).app Z := by
  unfold transpose
  rw [curry_pre_app]
  rfl

theorem untranspose_restrict (f : X ⟶ diagrams Y Z) (i : W ⟶ Y) :
    untranspose (f ≫ (pre i).app Z) = X ◁ i ≫ untranspose f := by
  rw [← transpose_back f,← transpose_restrict,untranspose_back,transpose_back]

def rotate (f : X ⊗ (interval ⊗ Y) ⟶ Z) : interval ⊗ X ⟶ diagrams Y Z :=
  transpose ((β_ interval X).hom ▷ Y ≫ (α_ X interval Y).hom ≫ f)

theorem rotate_at (f : X ⊗ (interval ⊗ Y) ⟶ Z) (i : Fin 2) :
    atBit _ i ≫ rotate f = transpose (X ◁ atBit _ i ≫ f) := by
  rw [rotate,← transpose_pre]
  rfl

theorem related_transpose {a b : Y ⟶ Inv.obj X} (h : Related a b) :
    Related (transpose (Inv.path a)) (transpose (Inv.path b)) := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact ⟨rotate (Inv.path f),by rw [rotate_at,Inv.path_pre],by rw [rotate_at,Inv.path_pre]⟩

end
end WeakUnits.Geometry.Joyal
