module
public import WeakUnits.TamAxisClasses
public import WeakUnits.FoldedCriterion

@[expose] public section

/-! # Recognition of an equivalence on zero-types by the map on components -/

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

open Theta.Positive.Rect.Multi (Onto OnHoms recognize)
open Pasting (Truncated)
variable {c : Chart X U} {d : Chart Y V} {f : Hom X Y} {q : Transform U V}

theorem recognizes_zero {K L : Simp} (p : Map K L) (h : Truncated K) (k : Truncated L)
    (a : Function.Injective p.components) (b : Function.Surjective p.components) : HEquiv p := by
  have w : TrivialFibration (Pasting.onDiscrete p.components) :=
    TrivialFibration.of_bijective (p := Pasting.onDiscrete p.components) (fun _ => a) (fun _ => b)
  have e : p.thenMap L.quotient = K.quotient.thenMap (Pasting.onDiscrete p.components) :=
    Map.ext p.quotient_natural
  apply HEquiv.cancel_right (HEquiv.of_trivial k)
  rw [e]
  exact (HEquiv.of_trivial h).comp (HEquiv.of_trivial w)

theorem Square.reflect_axis (s : Square c d f q) (p : Shape n) (k : Truncated (U.obj (idx p)))
    (l : Truncated (V.obj (idx p))) (a : Function.Injective (pcMap f p))
    (b : Function.Surjective (pcMap f p)) : HEquiv (q.val (idx p)) := by
  have w := recognizes_zero (onAxis f p) ((c.simp p).truncated k) ((d.simp p).truncated l) a b
  apply HEquiv.cancel_left (HEquiv.of_iso (c.simp p))
  have e : (onAxis f p).thenMap (d.simp p).to = (c.simp p).to.thenMap (q.val (idx p)) :=
    Map.ext (fun x => s x)
  rw [← e]
  exact w.comp (.of_iso _)

theorem Chart.object_image (c : Chart A S) (x : Obj A) :
    c.image (dobj A x) = (S.obj (0,(grid n).pt)).cls (c.obj x) := by
  exact (c.atLevel_zero (dobj A x)).symm

theorem Chart.object_iff (c : Chart A S) (k : Fold (n+1) S) (x y : Obj A) :
    Eqv (D A) (dobj A x) (dobj A y) ↔
      (S.obj (0,(grid n).pt)).cls (c.obj x) = (S.obj (0,(grid n).pt)).cls (c.obj y) :=
  ⟨fun e => (c.object_image x).symm.trans
    ((c.complete k _ _ e).trans (c.object_image y)),c.related k.injective⟩

end
end WeakUnits.Tamsamani.Coordinates
