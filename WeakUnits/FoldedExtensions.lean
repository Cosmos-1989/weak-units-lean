module
public import WeakUnits.OuterUniversal
public import WeakUnits.RowExtension
public import WeakUnits.TamCompletionMaps

@[expose] public section

/-! # Relative extension against all injectively fibrant complete folded diagrams -/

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

/-- The test is taken against all complete targets in this dimension,
with no truncation restriction on the target. -/
structure Universal (a : Transform U V) : Prop where
  mono : Mono a
  restrict : ∀ {W : Pre (grid n)}, Fold n W → TrivialFibration (a.into W)

theorem Universal.comp {f : Transform U V} {g : Transform V W}
    (h : Universal f) (l : Universal g) : Universal (f.thenMap g) :=
  ⟨fun x m _ _ e => h.mono x m (l.mono x m e),
    fun {_} k => TrivialFibration.seq (l.restrict k) (h.restrict k)⟩

theorem of_equivalence (a : Transform U V) (m : Mono a) (w : ∀ t, HEquiv (a.val t)) :
    Universal a :=
  ⟨m,fun {_} k => (Pasting.KanFibration.trivial_iff (Theta.Positive.Entire.kan m k.injective)).mpr
    (Theta.Positive.Entire.into_equiv w k.injective)⟩

theorem universal_replace (U : Pre (grid n)) : Universal (replace U) :=
  ⟨Theta.Positive.Row.replace_mono _,fun {_} k => row_universal _ k.injective⟩

theorem universal_outer (S : Pre (grid (n+1))) : Universal (OuterStep.η S) :=
  ⟨OuterStep.mono _,fun {_} k => OuterStep.universal _ k⟩

theorem universal_rows {f : Transform S T} (h : ∀ m, Universal (laneMap f m)) : Universal f :=
  have j : Mono f := fun x => (h x.1).mono x.2
  ⟨j,fun {_} k => Theta.Positive.Rect.Rows.enriched k.injective f j
    (fun a b => (h b).restrict (k.row a))⟩

theorem Universal.insertion (R : Completion n) (A : Space.{0} (n+1)) (m : Nat) :
    Universal (R.insert A m) :=
  of_equivalence _ (fun _ _ _ _ e => e)
    (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩)

end Completion
end
end WeakUnits.Tamsamani.Coordinates
