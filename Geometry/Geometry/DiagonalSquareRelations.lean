module
public import Geometry.DiagonalEquivalence
public import Geometry.QuasiWordSquare
public import Geometry.ProductIsomorphisms

@[expose] public section

/-! # A square of a bisimplicial set commutes in the homotopy category of its diagonal -/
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

open MonoidalCategory
open Joyal (across)
open Large (delta decode encode)

abbrev I := (Δ[1] : SSet.{1})

def endpt (i : Fin 2) : I _⦋0⦌ := encode (Delta.point i)

def edge : I.Edge (endpt 0) (endpt 1) :=
  Edge.mk (encode (Delta.ident 1))
    (SSet.stdSimplex.ext _ _ (fun i => by fin_cases i; rfl))
    (SSet.stdSimplex.ext _ _ (fun i => by fin_cases i; rfl))

def sheet (z : X.pt (1,()) 1) : I ⊗ I ⟶ diag X where
  app _ := ↾fun x => ⟨X.res (hor (decode x.1)) (decode x.2) z⟩
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ULift.ext (X.comp (hor (delta d.unop)) (hor (decode x.1))
      (delta d.unop) (decode x.2) z).symm

def row (z : X.pt (1,()) 1) (i : Fin 2) :=
  (across edge (Edge.id (endpt i))).map (sheet (X := X) z)

def col (z : X.pt (1,()) 1) (i : Fin 2) :=
  (across (Edge.id (endpt i)) edge).map (sheet (X := X) z)

theorem square (z : X.pt (1,()) 1) :
    homMk (row (X := X) z 0) ≫ homMk (col (X := X) z 1) =
      homMk (col (X := X) z 0) ≫ homMk (row (X := X) z 1) := by
  have a : (across edge (Edge.id (endpt 0))).CompStruct (across (Edge.id (endpt 1)) edge)
      (across edge edge) :=
    Edge.CompStruct.ofTruncated ((SSet.Truncated.Edge.CompStruct.compId edge.toTruncated).tensor
      (SSet.Truncated.Edge.CompStruct.idComp edge.toTruncated))
  have b : (across (Edge.id (endpt 0)) edge).CompStruct (across edge (Edge.id (endpt 1)))
      (across edge edge) :=
    Edge.CompStruct.ofTruncated ((SSet.Truncated.Edge.CompStruct.idComp edge.toTruncated).tensor
      (SSet.Truncated.Edge.CompStruct.compId edge.toTruncated))
  exact (homMk_comp_homMk (a.map (sheet (X := X) z))).trans
    (homMk_comp_homMk (b.map (sheet (X := X) z))).symm

theorem faithful (d : Fibrant X) : (mapHomotopyCategory (embed X)).Faithful := by
  obtain ⟨_,h⟩ := Rectangular.inverses d
  change h.equivalence.functor.Faithful
  infer_instance

end
end WeakUnits.Geometry.Localization.VertexTracks
