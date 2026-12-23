module
public import WeakUnits.TamOuterSegal

@[expose] public section

/-! # The DK comparison for all globular inputs with the recursive tuple conditions -/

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

open Theta.Positive.Rect.Tuple (induced send shift)
variable {f : Hom A (view S)}

theorem object_hit (r : RowTests f) (y : (objects S).obj 0) :
    ∃ x : Obj A, (objects S).cls (object S (f.app x)) = (objects S).cls y := by
  obtain ⟨x,h⟩ := (r.names (grid n).pt).onto y
  have a : ((label f).val (grid n).pt).app (m := 0) x = object S (f.app x) := by
    refine ((objects S).constant_zero _).trans ?_
    exact (congrArg (fun b => ((lane S 0).act b).app (object S (f.app x)))
      ((grid n).unique ((grid n).unit (grid n).pt)).symm).trans ((lane S 0).ident _)
  exact ⟨x,(congrArg (objects S).cls a.symm).trans h⟩

theorem rows_dk (r : RowTests f) (g : Globular A) : FibreDK f := by
  refine ⟨?_,fun a => restricted f r g a⟩
  intro y
  obtain ⟨x,h⟩ := object_hit r (object S y)
  exact ⟨x,(standard S).related r.injective h⟩

theorem outer_dk (q : Transform S T) (k : InjectiveFibrant S) (l : InjectiveFibrant T)
    (o : Onto q) (v : OnHoms q) : FibreDK (readMap q) := by
  have sq : Square (standard S) (standard T) (readMap q) q := fun _ => rfl
  constructor
  · intro y
    obtain ⟨z,b⟩ := o (object T y)
    obtain ⟨x,rfl⟩ := (standard S).obj_onto z
    exact ⟨x,(standard T).related l ((congrArg _ (sq.atObj x)).trans b)⟩
  intro a
  exact Square.dk (sq.onCut a) (Theta.Positive.Rect.Tuple.injective k _)
    (Theta.Positive.Rect.Tuple.injective l _) (fun t => (pushed_iff _ _ _ _ t).mpr (v _ t))

theorem outer_top (r : RowTests f) (q : Transform S T)
    (l : InjectiveFibrant T) (o : Onto q) (v : OnHoms q) : TopHoms T := by
  intro z
  have atNode (i : Fin 2) : ∃ x : Obj A, (objects T).cls
      ((q.val (0,(grid n).pt)).app (object S (f.app x))) = (objects T).cls (z i) := by
    obtain ⟨y,b⟩ := o (z i)
    obtain ⟨x,a⟩ := object_hit r y
    exact ⟨x,(congrArg (q.val (0,(grid n).pt)).components a).trans b⟩
  obtain ⟨a,e⟩ := Classical.skolem.mp atNode
  let d : Tuple A 1 := a
  obtain ⟨u,h⟩ := shift l (s := send q (named f d)) (t := z) e
  have w := piece_good f r d
  exact (push_top w.1 (Theta.Positive.Rect.Tuple.injective l _)
    ((induced q (named f d)).thenMap u) (fun t => (v _ t).comp (h t))).mp w.2

theorem comparison_step {R : Completion n} (s : Stable R) (c : Comparison R) :
    Comparison R.step := by
  intro A g h
  have r := rowTests s c g h
  have k := closed s c g h
  have l := OuterStep.fold k
  have o := OuterStep.unit_onto k
  have v := OuterStep.unit_homs k
  exact ⟨l,outer_top r _ l.injective o v,
    fibre_comp (rows_dk r g) (outer_dk _ r.injective l.injective o v)⟩

theorem comparison (n) : Comparison (resolve n) := by
  induction n with
  | zero => exact comparison_base
  | succ n ih => exact comparison_step (stable n) ih

end Completion
end
end WeakUnits.Tamsamani.Coordinates
