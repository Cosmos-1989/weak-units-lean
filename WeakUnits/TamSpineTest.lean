module
public import WeakUnits.TamTupleRestriction

@[expose] public section

/-! # The Segal maps on named tuples are pointwise equivalences -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Site (object_kan)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject Truncated)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V W : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj FibreDK Input Diagram fibre_comp fibre_cancel_right)
open Theta.Positive.Rect.Multi (Fold TopHoms Onto OnHoms recognize truncated truncated_iff)

open Recursive.Essential (layerMap)
open Theta.Positive.Row (fibrantModel fibrantMap replace replace_fibrant replace_equiv)
open Theta.Positive.Rect.Multi

namespace Completion

open Recursive (onEdges edge_square productMap)
open Recursive.Essential (detect product_DK transport)
open Theta.Positive.Rect.Tuple (links edge segal)

theorem fibre_products {E F : Fin m → Space.{0} n} (p : ∀ i, Hom (E i) (F i))
    (h : ∀ i, FibreDK (p i)) : FibreDK (productMap p) := by
  have a : ∀ i, Recursive.Essential.DK (mapD (p i)) := fun i => (detect _).mp (h i)
  have b (j : Fin m) : j ∈ List.finRange m := List.mem_finRange j
  apply (detect _).mpr
  refine (transport _ (tupleD E) (tupleD F) (D_products E _ b) (D_products F _ b)
    ?_).mpr (product_DK _ b (fun i => mapD (p i)) a)
  intro q k x
  induction x using Quotient.inductionOn with | _ z => rfl

variable (f : Hom A (view S))

theorem links_good (r : RowTests f) (a : Tuple A m) :
    Fold n (links S (named f a)) ∧ TopHoms (links S (named f a)) := by
  let E := fun i => EF S (edge (named f a) i)
  have t (i : Fin m) : Fold n (E i) ∧ TopHoms (E i) :=
    piece_good f r (a ∘ (spineEdge i).app)
  exact ⟨Fold.products (E := E) (fun i => (t i).1),
    TopHoms.products (E := E) (fun i => (t i).1.injective) (fun i => (t i).2)⟩

theorem on_edges (r : RowTests f) (g : Globular A) (a : Tuple A m) :
    FibreDK (onEdges f a) :=
  fibre_products (E := edgeFibre a)
    (F := edgeFibre (U := view S) (m := m) (fun i => f.app (a i)))
    (fun i => fibreNat f (a ∘ (spineEdge i).app)) (fun _ => restricted f r g _)

theorem spine_test (r : RowTests f) (g : Globular A) (h : Input A)
    (a : Tuple A m) (t) : HEquiv ((segal S (named f a)).val t) := by
  have w := piece_good f r a
  have v := links_good f r a
  let b : Tuple (view S) m := fun i => f.app (a i)
  have e : (fibreNat f a).comp (segalMap b) = (segalMap a).comp (onEdges f a) :=
    Hom.ext (edge_square f a)
  apply Square.named ((standard S).segal_square b)
    w.1 v.1 w.2 v.2 (g := fibreNat f a) (restricted f r g a)
  rw [e]
  exact fibre_comp (h m a).1 (on_edges f r g a)

end Completion
end
end WeakUnits.Tamsamani.Coordinates
