module
public import WeakUnits.RecursiveFunctors
public import WeakUnits.MarkedRectangles

@[expose] public section

/-! # Realization of recursive four-dimensional inputs in the marked Θ model -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Labels (FamilyOf down Correct Related)
open Labels.Arrays (LayerTest)
open Rect.Prolong.Tables (ProductCompatible)

open Native.String (point bead readBead peel)
open Labels.Arrays (UnitMarking IsIdentity Closed)
open Labels (atoms ClassOf)
open Disks (globes)

open Labels.Arrays (Admits WeakAt point_marks point_acts)

namespace Recursive
variable (r : Recursive U) (s : Recursive V)

open Pasting (HEquiv)
open Realization (insert project)

theorem mapping (U : Four.{0}) {T : Pre (theta 4)} (k : Outer.CompleteSegal T) :
    Pasting.TrivialFibration (project (marks U) T) ∧
    HEquiv (Disks.comparison (marks U) T) ∧
    HEquiv ((project (marks U) T).thenMap (Disks.comparison (marks U) T)) := by
  have a : Pasting.TrivialFibration (project (marks U) T) := Realization.lifting (marks U) k
  have b := Disks.marked_rect (marks U) T k.fibrant
  exact ⟨a,b,(HEquiv.of_trivial a).comp b⟩

theorem natural {u : StrictMap U V} (e : StrictMap.Unital u) :
    (Realization.insert (marks U)).seq (arrow (site 4) (action e)) =
      (onNerve u).seq (Realization.insert (marks V)) :=
  Realization.natural (marked e)

include r

theorem realization :
    (Outer.CompleteSegal (real U) ∧ (topRim 3).ZeroFibres (real U)) ∧
    HomComparison U ∧ ProductCompatible (D₀ U) ∧
    (∀ T : Pre (theta 4), Outer.CompleteSegal T →
      HEquiv (project (marks U) T) ∧ HEquiv (Disks.comparison (marks U) T)) ∧
    ∀ {V : Four.{0}} (s : Recursive V) (u : StrictMap U V),
      (PreservesUnits r s u ↔ StrictMap.Unital u) ∧
      ∀ e : StrictMap.Unital u, Realization.Pointwise (action e) ↔ DK e :=
  ⟨⟨is_complete U,r.truncated⟩,r.comparisons,r.products,
    fun _ t => ⟨.of_trivial (mapping U t).1,(mapping U t).2.1⟩,
    fun s u => ⟨r.maps_iff s u,r.dk s⟩⟩

end Recursive

end FourNerve
end Native
end
end WeakUnits.Cells
