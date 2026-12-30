module
public import Geometry.DiagramEndpoints
public import Geometry.WalkingIsomorphism

@[expose] public section

/-! # A directed cylinder induces a natural transformation on homotopy categories -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z T : SSet.{u}}
open SimplicialHo
open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)
open Large (encode)
open Tamsamani (Delta)
def coordinate (j : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  encode (Prism.stamp j 0)

def step : (Δ[1] : SSet.{u}).Edge (coordinate 0) (coordinate 1) :=
  Edge.mk (encode (Delta.ident 1))
    (SSet.stdSimplex.ext _ _ (fun i => by fin_cases i; rfl))
    (SSet.stdSimplex.ext _ _ (fun i => by fin_cases i; rfl))

def vertical (x : X _⦋0⦌) :
    (Δ[1] ⊗ X).Edge ((endAt X 0).app _ x) ((endAt X 1).app _ x) :=
  Edge.ofTruncated (step.toTruncated.tensor (Truncated.Edge.id (X := (truncation 2).obj X) x))

/-- Naturality is the commuting square in the product homotopy category. -/
def across (X : SSet.{u}) :
    mapHomotopyCategory (endAt X 0) ⟶ mapHomotopyCategory (endAt X 1) :=
  Truncated.HomotopyCategory.mkNatTrans
    (fun x => homMk (vertical (X := X) x)) (by
      intro x y e
      let a := Edge.ofTruncated (X := X) e
      change (mapHomotopyCategory _).map (homMk a) ≫ _ =
        _ ≫ (mapHomotopyCategory _).map (homMk a)
      rw [mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk]
      exact (Truncated.HomotopyCategory.BinaryProduct.square step.toTruncated e).symm)

def sweep (p : Δ[1] ⊗ X ⟶ Y) :
    mapHomotopyCategory (endAt X 0 ≫ p) ⟶ mapHomotopyCategory (endAt X 1 ≫ p) :=
  eqToHom (map_comp _ _) ≫ Functor.whiskerRight (across X) (mapHomotopyCategory p) ≫
    eqToHom (map_comp _ _).symm

theorem iso_at (p : Δ[1] ⊗ X ⟶ Y) (x : X _⦋0⦌)
    (h : IsoEdge (X := Y) (atPoint p x)) :
    IsIso ((sweep p).app (HomotopyCategory.mk (X := X) x)) := by
  have t : IsIso ((mapHomotopyCategory p).map (homMk (vertical (X := X) x))) := by
    rw [mapHomotopyCategory_map_homMk]
    exact (isIso_iff _).mpr h
  unfold sweep
  rw [NatTrans.comp_app,NatTrans.comp_app,Functor.whiskerRight_app]
  have a : IsIso ((mapHomotopyCategory p).map
      ((across X).app (HomotopyCategory.mk (X := X) x))) := t
  infer_instance

end
end WeakUnits.Geometry.Joyal.Flow
