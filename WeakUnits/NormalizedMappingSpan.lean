module
public import WeakUnits.LabelledMappingModel
public import WeakUnits.DirectCompletionLocalization

@[expose] public section

/-! # Comparing the labelled localization with the functorial unit on mapping complexes -/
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

def normalized (n : Nat) := (DirectUnit.associated n).follow (realize n)

def change (n : Nat) : Change (model n) (normalized n) :=
  (DirectUnit.comparison n).after (realize n)

abbrev transition (L : (algebraic n).Obj) := (change n).val L

theorem weak (L : (algebraic n).Obj) : Theory.Pointwise (transition L) :=
  (change n).weak L

abbrev other (L K : (algebraic n).Obj) :=
  ((normalized n).obj L).val.maps ((normalized n).obj K).val

abbrev mixed (L K : (algebraic n).Obj) :=
  ((model n).obj L).val.maps ((normalized n).obj K).val

def raiseTarget (L K : (algebraic n).Obj) : Map (maps L K) (mixed L K) :=
  (transition K).out ((model n).obj L).val

def lowerSource (L K : (algebraic n).Obj) : Map (other L K) (mixed L K) :=
  (transition L).into ((normalized n).obj K).val

theorem comparison (L K : (algebraic n).Obj) :
    HEquiv (raiseTarget L K) ∧ HEquiv (lowerSource L K) :=
  ⟨Rezk.Kan.Enriched.Reflection.out_equiv (weak K) ((model n).obj K).property.injective
    ((normalized n).obj K).property.injective _,
    Entire.into_equiv (weak L) ((normalized n).obj K).property.injective⟩

theorem square (f : (algebraic n).Hom L K) :
    ((model n).map f).thenMap (transition K) = (transition L).thenMap ((normalized n).map f) :=
  (change n).natural f

theorem point (f : (algebraic n).Hom L K) :
    (raiseTarget L K).app ((model n).map f).plain =
      (lowerSource L K).app ((normalized n).map f).plain :=
  congrArg Transform.plain (square f)

theorem classes (f g : (algebraic n).Hom L K) :
    (maps L K).cls ((model n).map f).plain = (maps L K).cls ((model n).map g).plain ↔
    (other L K).cls ((normalized n).map f).plain =
      (other L K).cls ((normalized n).map g).plain := by
  have wf := congrArg (mixed L K).cls (point f)
  have wg := congrArg (mixed L K).cls (point g)
  have w := comparison L K
  exact ⟨fun h => w.2.one (wf.symm.trans ((congrArg (raiseTarget L K).components h).trans wg)),
    fun h => w.1.one (wf.trans ((congrArg (lowerSource L K).components h).trans wg.symm))⟩

end DiagonalModel
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
