module
public import WeakUnits.TamFibrantMaps

@[expose] public section

/-! # Coordinate comparison on every consecutive edge of a tuple -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj Cell Eqv Step Related pair face eqv_map)
open Theta.Positive.Rect.Tuple (walk connected)
open Theta.Positive.Rect.Multi (Fold TopHoms)

open Theta.Positive.Assembly (fullProd)
open Theta.Positive.Rect.Tuple (links segal edge segal_equiv)
open Recursive.Essential (FibreDK)

def Chart.products {I : Type} {A : I → Space.{0} n} {R : I → Pre (grid n)}
    (c : ∀ i, Chart (A i) (R i)) : Chart (product A) (fullProd R) where
  map := ⟨fun x i => (c i).map.app (x i),fun b s x => funext fun i => (c i).map.nat b s (x i)⟩
  iso := Recursive.product_iso (fun i => (c i).map) (fun i => (c i).iso)

def Chart.chain (c : Chart A S) (a : Tuple A m) :
    Chart (product (edgeFibre a)) (links S (c.list a)) :=
  Chart.products (A := edgeFibre a) (R := fun i => EF S (edge (c.list a) i))
    (fun i => c.cut (a ∘ (spineEdge i).app))

theorem Chart.restrict (c : Chart A S) (x : A.pt (cons m p) k) (d : Delta l m) :
    c.map.app (A.res (join d (Op.ident p)) (Delta.ident k) x) =
      ((move S (ordinal d)).val (idx p)).app (c.map.app x) :=
  (c.map.nat _ _ x).trans ((view_hor _ _ _).trans
    (congrArg (fun u => (S.act (x := (l,idx p)) (y := (m,idx p)) u).app (c.map.app x))
      (Prod.ext rfl (op_ident _))))

theorem Chart.segal_square (c : Chart A S) (a : Tuple A m) :
    Square (c.cut a) (c.chain a) (segalMap a) (segal S (c.list a)) :=
  fun x => funext fun i => Subtype.ext (c.restrict x.val (spineEdge i))

theorem Chart.segal_dk (c : Chart A S) (k : Fold (n+1) S) (a : Tuple A m) :
    FibreDK (segalMap a) :=
  Square.dk (c.segal_square a) (k.onTuple _).injective
    (Theta.Positive.Assembly.injective (Y := fun i => EF S (edge (c.list a) i))
      (fun _ => (k.onTuple _).injective))
    (segal_equiv k.injective k.1.spines _)

end
end WeakUnits.Tamsamani.Coordinates
