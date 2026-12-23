module
public import WeakUnits.TamDiscretization
public import WeakUnits.BoundaryLifting

@[expose] public section

/-! # The component projection of the middle diagram is objectwise a trivial fibration -/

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

open Pasting (val_eq PartialMap Truncated)
open Pasting.Skeleta (boundary misses)

theorem omitted {u : Arrow k m} (e : (boundary m).has u) : Miss (simplex u) := by
  obtain ⟨j,h,l⟩ := misses e
  exact ⟨⟨j,Nat.lt_succ_of_le h⟩,fun i r => l i.val _ (congrArg Fin.val r)⟩

theorem proper {d : Delta k m} (e : Miss d) : (boundary m).has (ordinal d) := by
  obtain ⟨j,h⟩ := e
  rintro ⟨s,p⟩
  exact h ((simplex s).app j) (congrArg (fun u => (simplex u).app j) p)

theorem truncated_axis (h : Fills X p) : Truncated (axis X p) := by
  apply Pasting.Skeleta.trivial_iff.mpr
  intro m a b e
  let c : Pc X p := b.val (Arrow.ident m) trivial
  have t {k} (u : Arrow k m) : b.val u trivial = c :=
    b.natural u (Arrow.ident m) trivial
  let r : Boundary X p c m :=
    { face d l := a.val (ordinal d) (proper l)
      comm s d l := (a.natural (ordinal s) (ordinal d) (proper l)).symm
      fixed d l := (val_eq e (ordinal d) (proper l)).trans (t _) }
  obtain ⟨x,z,l⟩ := h c m r
  refine ⟨⟨fun u _ => (axis X p).act u x,fun u d _ => ((axis X p).comp u d x).symm⟩,
    PartialMap.ext fun u v => l (simplex u) (omitted v),?_⟩
  exact PartialMap.ext fun u _ => (((axis X p).quotient.natural u x).trans z).trans (t u).symm

theorem fills_iff (X : Space.{0} n) (p : Shape n) : Fills X p ↔ Truncated (axis X p) :=
  ⟨truncated_axis,fills⟩

def discreteAxis (X : Space.{0} n) (p : Shape n) :
    SimpIso (Pasting.discrete (Pc X p)) (axis (discrete X) p) where
  to := ⟨fun x => x,fun _ x => ((discrete X).ident (p := p) (k := 0) x).symm⟩
  inv := ⟨fun x => x,fun _ x => (discrete X).ident (p := p) (k := 0) x⟩
  left _ := rfl
  right _ := rfl

theorem left_trivial (h : FibreCondition X) (p : Shape n) :
    TrivialFibration (onAxis (left X) p) :=
  fun i => TrivialFibration.seq (p := (axis (H X) p).quotient)
    (q := (discreteAxis (H X) p).to) (truncated_axis (left_lifting X h p))
      (discreteAxis (H X) p).trivial i

end
end WeakUnits.Tamsamani.Coordinates
