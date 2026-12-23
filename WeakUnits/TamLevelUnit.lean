module
public import WeakUnits.TamRowExtension

@[expose] public section

/-! # A natural unit for rowwise replacement and the outer completion -/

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

variable (R : Completion n)

theorem outer_apply (u : Arrow l m) (x : (layer A m).pt p k) :
    (R.η (layer A l)).app ((operator A u).app x) =
    ((R.map (operator A u)).val (idx p)).app ((R.η (layer A m)).app x) :=
  congrArg (fun a => Hom.app a (p := p) (k := k) x) (R.natural (operator A u)).symm

def levelUnit (A : Space.{0} (n+1)) : Hom A (view (R.levels A)) where
  app := fun {p k} x => (R.η (layer A p.1)).app (p := p.2) (k := k) x
  nat := by
    rintro ⟨l,p⟩ ⟨m,q⟩ k r ⟨u,b⟩ s x
    let z := (operator A (ordinal u)).app (p := q) (k := r) x
    have h : (layer A l).res b s z = A.res (join u b) s x := by
      change A.res _ _ (A.res _ _ x) = _
      erw [A.comp]
      exact congrArg (fun w => A.res (join u w) s x) (Op.comp_id b)
    change (R.η (layer A l)).app (p := p) (k := k) (A.res (join u b) s x) = _
    erw [← h,(R.η (layer A l)).nat]
    exact congrArg (fun w => (view (R.obj (layer A l))).res b s w)
      (R.outer_apply (ordinal u) (A := A) (p := q) (k := r) x)

theorem level_natural (f : Hom A B) :
    (R.levelUnit A).comp (readMap (R.levelMap f)) = f.comp (R.levelUnit B) := by
  apply Hom.ext
  rintro ⟨m,p⟩ k x
  exact congrArg (fun a => Hom.app a (p := p) (k := k) x) (R.natural (layerMap f m))

abbrev rows (A : Space.{0} (n+1)) := fibrantModel (R.levels A)
abbrev rowsMap (f : Hom A B) : Transform (R.rows A) (R.rows B) := fibrantMap (R.levelMap f)

theorem rows_injective (A : Space.{0} (n+1)) : InjectiveFibrant (R.rows A) :=
  replace_fibrant (X := R.levels A) fun t => object_kan (R.injective (layer A t.1)) t.2

def toRows (A : Space.{0} (n+1)) : Hom A (view (R.rows A)) :=
  (R.levelUnit A).comp (readMap (replace _))

theorem rows_natural (f : Hom A B) :
    (R.toRows A).comp (readMap (R.rowsMap f)) = f.comp (R.toRows B) :=
  (congrArg (fun a => (R.levelUnit A).comp (readMap a))
    (Theta.Positive.Row.replace_natural (R.levelMap f))).trans
      (congrArg (fun a => a.comp (readMap (replace (R.levels B)))) (R.level_natural f))

def step : Completion (n+1) where
  obj A := OuterStep.obj (R.rows A)
  map f := OuterStep.map (R.rowsMap f)
  one A := by
    unfold rowsMap
    rw [levelMap_one,Theta.Positive.Row.fibrant_id,OuterStep.map_id]
  mul f g := by
    unfold rowsMap
    rw [levelMap_mul,Theta.Positive.Row.fibrant_comp,OuterStep.map_comp]
  injective _ := Theta.SmallObject.Replacement.fibrant _
  η A := (R.toRows A).comp (readMap (OuterStep.η _))
  natural f :=
    (congrArg (fun a => (R.toRows _).comp (readMap a))
      (OuterStep.natural (R.rowsMap f))).trans
      (congrArg (fun a => a.comp (readMap (OuterStep.η _))) (R.rows_natural f))

end Completion
end
end WeakUnits.Tamsamani.Coordinates
