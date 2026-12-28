module
public import Geometry.ArrowFunctoriality

@[expose] public section

/-! # An actual edge at every vertex of the arrow mapping space -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings)
open MG (endsOf)
open SSet (π₀ Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
variable {a b : X _⦋0⦌}

abbrev corner (X : SSet.{1}) (a : X _⦋0⦌) : MG.Object (nerve X) :=
  constantGrid (X := X) a

theorem pair_tuple (a b : X _⦋0⦌) :
    asTuple (pairVertices (X := X) a b) = endsOf (corner X a) (corner X b) := by
  funext i
  fin_cases i <;> rfl

def reindex {A : Space.{1} 1} {u v : Tuple A m} (h : u = v) :
    strings A u ≅ strings A v := eqToIso (congrArg (strings A) h)

theorem reindex_val {A : Space.{1} 1} {u v : Tuple A m} (h : u = v)
    (z : (strings A u) _⦋n⦌) : ((reindex h).hom.app (op ⦋n⦌) z).val = z.val := by
  subst v
  rfl

def inRow (z : (MappingSpace X a b) _⦋0⦌) :
    (horizontal (nerve X)).Edge (Ho.actual (corner X a)) (Ho.actual (corner X b)) :=
  Ho.asEdge ((reindex (pair_tuple (X := X) a b)).hom.app (op ⦋0⦌) z)

theorem inRow_val (z : (MappingSpace X a b) _⦋0⦌) : (inRow z).edge = z.val :=
  reindex_val (pair_tuple (X := X) a b) z

def edgeAt (z : (MappingSpace X a b) _⦋0⦌) : X.Edge a b :=
  let t := (inRow z).map (rowIso X).hom
  Edge.mk t.edge (t.src_eq.trans (cut_id _)) (t.tgt_eq.trans (cut_id _))

theorem edgeAt_val (z : (MappingSpace X a b) _⦋0⦌) :
    (edgeAt z).edge = (z.val : Grid X 1 0).app (Delta.ident 1) (Delta.drop 1) :=
  congrArg (fun v : Grid X 1 0 => v.app (Delta.ident 1) (Delta.drop 1)) (inRow_val z)

theorem edgeAt_row (z : (MappingSpace X a b) _⦋0⦌) :
    (edgeAt z).map (rowIso X).inv = inRow z := by
  apply Edge.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (rowIso X).hom_inv_id _)
    (inRow z).edge

end
end WeakUnits.Geometry.Rectangular
