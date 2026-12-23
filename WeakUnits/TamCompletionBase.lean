module
public import WeakUnits.TamLevelUnit

@[expose] public section

/-! # The starting dimension and the strict recursive functor -/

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

open Theta.SmallObject.Replacement (on_kan)
open Pasting (KanFibration discrete_kan)

def Stable (R : Completion n) : Prop := ∀ {X : Space.{0} n} {U : Pre (grid n)},
  Chart X U → Fold n U → ∀ p, HEquiv (onAxis (R.η X) p)

def Comparison (R : Completion n) : Prop := ∀ {X : Space.{0} n}, Globular X → Diagram X →
  Fold n (R.obj X) ∧ TopHoms (R.obj X) ∧ FibreDK (R.η X)

variable {L M : Space.{0} 0}

def point (L : Space.{0} 0) : Pre (grid 0) where
  obj _ := axis L ()
  act _ := Pasting.identity _
  ident _ := rfl
  comp _ _ _ := rfl

def pointMap (f : Hom L M) : Transform (point L) (point M) :=
  ⟨fun _ => onAxis f (),fun _ _ => rfl⟩

def start (L : Space.{0} 0) : Hom L (view (point L)) := ⟨fun x => x,fun _ _ _ => rfl⟩

def base : Completion 0 where
  obj L := Theta.SmallObject.Replacement.model (point L)
  map f := Theta.SmallObject.Replacement.map (pointMap f)
  one _ := Theta.Positive.Entire.Fill.map_id _ _
  mul f g := Theta.Positive.Entire.Fill.map_seq _ (pointMap f) (pointMap g)
  injective _ := Theta.SmallObject.Replacement.fibrant _
  η L := (start L).comp (readMap (Theta.SmallObject.Replacement.unit (point L)))
  natural f := congrArg (fun q => (start _).comp (readMap q))
    (Theta.SmallObject.Replacement.natural (pointMap f))

def resolve : (n : Nat) → Completion n
  | 0 => base
  | n+1 => (resolve n).step

theorem stable_kan (k : KanObject (axis L ())) (p : Shape 0) :
    HEquiv (onAxis (base.η L) p) :=
  HEquiv.cancel_right (HEquiv.of_iso (verticalIso _ p))
    (on_kan (X := point L) (fun _ => k) (idx p))

theorem stable_base : Stable base := by
  intro L U c h
  exact stable_kan (KanFibration.domain (TrivialFibration.kan (c.simp ()).trivial)
    (object_kan h.injective _))

theorem comparison_base : Comparison base := by
  intro L _ h
  have t : Truncated (axis L ()) := truncated_axis (h.2 ())
  have k : KanObject (axis L ()) := KanFibration.domain
    (p := (axis L ()).quotient) (TrivialFibration.kan t) (discrete_kan _)
  have v := on_kan (X := point L) (fun _ => k) ()
  exact ⟨base.injective L,(Truncated.iff_of_equiv k
    (object_kan (base.injective L) ()) v).mp t,components (base.η L) (n := 0) (p := ()) (stable_kan k ())⟩

end Completion
end
end WeakUnits.Tamsamani.Coordinates
