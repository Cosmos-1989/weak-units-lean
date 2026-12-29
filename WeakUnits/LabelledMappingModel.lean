module
public import WeakUnits.FaithfulAssembly
public import WeakUnits.OuterLocalizedFamilies

@[expose] public section

/-! # The complete presheaf model of localized labelled-algebra maps -/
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


namespace DiagonalModel

open Rezk.Kan.Enriched (via)
open Rezk.Kan.Enriched.ViaModels (Comparison)
open Multi.Presentation (folded)
variable {L K D : (algebraic n).Obj}

def model (n : Nat) := (assemble n).follow (realize n)

theorem faithful (n : Nat) {L K : (algebraic n).Obj} :
    Function.Injective ((model n).map (a := L) (b := K)) :=
  fun _ _ e => assemble_faithful n (X := L) (Y := K)
    (Derived.faithful ((assemble n).obj L).val ((assemble n).obj K).val e)

theorem equivalence (n : Nat) : Rezk.Kan.MG.Equivalence (model n) :=
  Rezk.Kan.MG.Equivalence.comp (labels_localization n).swap.infinity (localization n).infinity

def representation (p : Rezk.Kan.MG.Presents (via (Fold (n+1)))) :
    Comparison (model n) (algebraic_ids n) where
  theory := folded (n+1)
  presents := p
  equivalence := equivalence n
  injective {X Y} := faithful n (L := X) (K := Y)

theorem detects (f : (algebraic n).Hom L K) :
    Diagram.DK f ↔ Theory.Pointwise ((model n).map f) :=
  (assemble_iff f).trans (completion_iff ((assemble n).obj L).property
    ((assemble n).obj K).property _)

abbrev maps (L K : (algebraic n).Obj) := ((model n).obj L).val.maps ((model n).obj K).val

theorem kan (L K : (algebraic n).Obj) : KanObject (maps L K) :=
  Entire.mapping_kan _ ((model n).obj K).property.injective

theorem precomposition (f : (algebraic n).Hom L K) :
    Diagram.DK f ↔ Function.Surjective (((model n).map f).into ((model n).obj L).val).components ∧
      Function.Injective (((model n).map f).into ((model n).obj K).val).components :=
  (assemble_iff f).trans (Derived.pre_test ((assemble n).obj L).property
    ((assemble n).obj K).property _)

theorem postcomposition (f : (algebraic n).Hom L K) :
    Diagram.DK f ↔ Function.Surjective (((model n).map f).out ((model n).obj K).val).components ∧
      Function.Injective (((model n).map f).out ((model n).obj L).val).components :=
  (assemble_iff f).trans (Derived.post_test ((assemble n).obj L).property
    ((assemble n).obj K).property _)

end DiagonalModel
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
