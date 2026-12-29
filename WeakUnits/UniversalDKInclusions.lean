module
public import WeakUnits.CompletionByTuples
public import WeakUnits.FoldedExtensions

@[expose] public section

/-! # Strict lifting along monic Dwyer–Kan equivalences -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

namespace DwyerKan
open Prolong.Full (axis AxisComplete axis_transport)
open CategoryObject (values values_good morphism)
variable {P : Inner C}

open Multi (Fold Onto OnHoms)
open Multi.OuterStep (obj map η fold unit_homs unit_onto)
open OverConstant (hom_objects rows_of_homs)
variable {U V W : Pre (product (n+1))}


open Tamsamani.Coordinates.Completion (Universal Local)
open SmallObject (Mono)
namespace Completes
variable {f : Transform U V}

theorem iff_dk (d : Input U) (e : Fold (n+1) V) (f : Transform U V) :
    Completes f ↔ Test ((hom_objects _ _).mp e).1 f := by
  have v := (hom_objects _ _).mp e
  exact ⟨fun c => c.dk,fun h => ⟨d.toReduced,e,(tuples_iff d v.1 f).mpr h.2,
    (cover_iff _ v.2 f).mp h.1⟩⟩

theorem iff_local (d : Input U) (e : Fold (n+1) V) (f : Transform U V) :
    Completes f ↔ Local f :=
  (iff_dk d e f).trans (mapping_iff d _ f)

theorem of_mono (h : Local f) (j : Mono f) : Universal f :=
  ⟨j,fun {_} k => (KanFibration.trivial_iff (Entire.kan j k.injective)).mpr (h k)⟩

theorem universal (c : Completes f) (j : Mono f) : Universal f :=
  of_mono c.restriction j

theorem iff_universal (d : Input U) (e : Fold (n+1) V) (f : Transform U V) (j : Mono f) :
    Completes f ↔ Universal f :=
  (iff_local d e f).trans ⟨fun h => of_mono h j,fun h {_} k => HEquiv.of_trivial (h.restrict k)⟩

end Completes

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
