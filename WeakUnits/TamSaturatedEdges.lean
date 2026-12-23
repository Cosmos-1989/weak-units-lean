module
public import WeakUnits.TamClassImage

@[expose] public section

/-! # The two endpoints of an identity component in the complete axis -/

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

open Recursive.Essential (FibreDK Input Diagram detect_T comparison_span)
open Theta.Positive.Rect.Multi (truncated truncated_iff)
open Ordinary (RelFun)

open Recursive.Essential (pull label cl_eq represented reflected globular mul_restrict
  d02 d13 d012 d123 identity multiply hit_three isomorphic)
open Theta.Positive.Rect.Prolong.Full (AxisComplete identityAt side)
open Theta.Positive.Rect.Prolong.Full renaming axis → level
variable {x y : Obj A}

variable {c : Chart A S}

def along (S : Pre (grid (n+1))) (d : Delta l m) : Map (level S m) (level S l) :=
  (move S (ordinal d)).val (grid n).pt

theorem Chart.naturalLevel (c : Chart A S) (d : Delta l m) (u : Cell (D A) m) :
    c.atLevel (pull (D A) d u) = (along S d).components (c.atLevel u) := by
  induction u using Quotient.inductionOn with
  | _ x =>
    apply congrArg (level S l).cls
    exact (congrArg ((lane S l).act (baseMap n)).app (c.restrict x.val d)).trans
      ((move S (ordinal d)).natural (baseMap n) (c.map.app x.val)).symm

theorem Chart.atLevel_zero (c : Chart A S) (x : Obj (D A)) :
    c.atLevel (m := 0) x = c.image x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    apply congrArg (level S 0).cls
    have e : (show (grid (n+1)).hom (grid (n+1)).pt (idx (zero (n+1))) from
        (Arrow.ident 0,baseMap n)) = baseMap (n+1) := by
      have v (a : (grid (n+1)).Obj) (f g : (grid (n+1)).hom a (idx (zero (n+1)))) : f = g := by
        obtain ⟨p,rfl⟩ := idx_surj a
        exact terminal f g
      exact v _ _ _
    exact congrArg (fun u => (S.act u).app (c.map.app x.val)) e

theorem Chart.atLevel_identity (c : Chart A S) (x : Obj (D A)) :
    c.atLevel (pull (D A) (Delta.drop 1) x) = (identityAt S).components (c.image x) :=
  (c.naturalLevel (Delta.drop 1) x).trans
    (congrArg (identityAt S).components (c.atLevel_zero x))

theorem pair_vertex {u : Cell (D A) 1} {x y : Obj (D A)}
    (v : Over (D A) (pair (D A) x y) u) (i : Fin 2) :
    pull (D A) (Delta.point i) u = pair (D A) x y i := by
  refine (v i).trans ?_
  rw [← Op.to_zero (Op.ident (zero n)),← Delta.to_zero (Delta.ident 0)]
  exact (D A).ident _

theorem identity_vertex (S : Pre (grid (n+1))) (i : Fin 2) (a : (level S 0).components) :
    (along S (Delta.point i)).components ((identityAt S).components a) = a := by
  induction a using Quotient.inductionOn with
  | _ x =>
    apply congrArg (level S 0).cls
    exact (S.comp (x := (0,(grid n).pt)) (y := (1,(grid n).pt)) (z := (0,(grid n).pt))
      (Arrow.pick i,(grid n).unit _) (Pasting.Graph.collapse 1,(grid n).unit _) x).trans
      ((congrArg (fun u => (S.act u).app x)
        (((grid (n+1)).unique _).trans ((grid (n+1)).unique ((grid (n+1)).unit _)).symm)).trans
          (S.ident x))

theorem Chart.endpoints {x y : Obj (D A)} {u : Cell (D A) 1}
    (v : Over (D A) (pair (D A) x y) u)
    (a : (level S 0).components) (e : c.atLevel u = (identityAt S).components a) :
    c.image x = c.image y := by
  have h (i : Fin 2) : c.image (pair (D A) x y i) = a :=
    (congrArg c.image (pair_vertex v i)).symm.trans
      ((c.atLevel_zero _).symm.trans ((c.naturalLevel (Delta.point i) u).trans
        ((congrArg _ e).trans (identity_vertex S i a))))
  exact (h 0).trans (h 1).symm

end
end WeakUnits.Tamsamani.Coordinates
