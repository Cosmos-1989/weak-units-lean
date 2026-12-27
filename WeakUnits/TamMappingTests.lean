module
public import WeakUnits.TamUniversal
public import WeakUnits.TamRealization

@[expose] public section

/-! # Detection of Tamsamani equivalences by mapping into complete n-fold diagrams -/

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
open Theta.SmallObject (Mono)

open Theta.Positive.Row (at_entry)

theorem between (k : Fold n U) (l : Fold n V) (a : Transform U V) :
    Local a ↔ ∀ x, HEquiv (a.val x) := by
  refine ⟨fun h => ?_,fun w {_} p => Theta.Positive.Entire.into_equiv w p.injective⟩
  obtain ⟨s,e⟩ := (h k).onto (Transform.id U).plain
  rw [← Transform.plain_forget s] at e
  let b := Transform.forget s
  have left : (U.maps U).cls (a.thenMap b).plain = (U.maps U).cls (Transform.id U).plain := e
  have right : (V.maps V).cls (b.thenMap a).plain = (V.maps V).cls (Transform.id V).plain :=
    (h l).one (congrArg (a.out U).components left)
  exact fun x => ⟨b.val x,at_entry left x,at_entry right x⟩

theorem detection (k : Fold n (completed U)) (l : Fold n (completed V)) (a : Transform U V) :
    Local a ↔ ∀ x, HEquiv ((applyMap a).val x) :=
  (local_iff a).trans (between k l _)

theorem discrete_mapping_test (k : Recursive.Essential.T (view U)) (l : Recursive.Essential.T (view V))
    (a : Transform U V) :
    Local a ↔ Recursive.Essential.DK (readMap a) :=
  (detection (of_discrete k).fold (of_discrete l).fold a).trans
    (criterion (P := ⟨view U,k⟩) (Q := ⟨view V,l⟩) (readMap a))

theorem coherent (k : Fold n (completed U)) :
    ((completed U).maps (completed (completed U))).cls (applyMap (into U)).plain =
      ((completed U).maps (completed (completed U))).cls (into (completed U)).plain := by
  have t := push_fold k ((resolve n).injective _) (into _) (into_equiv k)
  apply (into_local U t).one
  exact congrArg (fun s => (U.maps _).cls (Transform.plain s)) (into_natural (into U)).symm

end Completion
end
end WeakUnits.Tamsamani.Coordinates
