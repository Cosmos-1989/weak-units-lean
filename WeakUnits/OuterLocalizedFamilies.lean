module
public import WeakUnits.TransportMappingFamilies
public import WeakUnits.FaithfulOuterCompletion

@[expose] public section

/-! # The canonical product and coproduct families in the Dwyer–Kan localization -/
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


namespace Derived
open Rezk.Kan.Enriched (via)
open Rezk.Kan.Enriched.ViaModels (Comparison)
open Multi.Presentation (folded)

open Rezk.Kan (Invertible)
open Rezk.Kan.Enriched.ViaModels (testCone testCocone cone_iff cocone_iff cone cocone)
open Rezk.Kan.Basis (hom_equiv)
open Assembly (fullProd fullSum project includeSum)
variable {I : Type} (R : I → (relative n).Obj)

def prodObj : (relative n).Obj :=
  ⟨fullProd (fun i => (R i).val),Products.input (fun i => (R i).property)⟩

def sumObj : (relative n).Obj :=
  ⟨fullSum (fun i => (R i).val),Coproducts.input (fun i => (R i).property)⟩

def π (i : I) : (relative n).Hom (prodObj R) (R i) := project (fun j => (R j).val) i

def ι (i : I) : (relative n).Hom (R i) (sumObj R) := includeSum (fun j => (R j).val) i

theorem cone_equiv (T : (relative n).Obj) :
    Invertible (Rezk.Kan.Enriched.ViaModels.cone (realize n) (Y := prodObj R) (R := R) (π R) T) := by
  have e : Rezk.Kan.Enriched.ViaModels.cone (realize n) (Y := prodObj R) (R := R) (π R) T =
      Rezk.Kan.Basis.asHom (toProduct T.val (fun i => (R i).val)) :=
    Tamsamani.Hom.ext fun t => funext fun i => (project_at t i).symm
  rw [e]
  exact hom_equiv (products _ (fun i => (R i).property))

theorem cocone_equiv (T : (relative n).Obj) :
    Invertible (Rezk.Kan.Enriched.ViaModels.cocone (realize n) (X := sumObj R) (R := R) (ι R) T) := by
  have e : Rezk.Kan.Enriched.ViaModels.cocone (realize n) (X := sumObj R) (R := R) (ι R) T =
      Rezk.Kan.Basis.asHom (fromSum (fun i => (R i).val) T.val) :=
    Tamsamani.Hom.ext fun t => funext fun i => (inject_at t i).symm
  rw [e]
  exact hom_equiv (coproducts (fun i => (R i).property) T.property)

theorem localized_product (p : Rezk.Kan.MG.Presents (via (Fold (n+1)))) (T : (relative n).Obj) :
    Invertible (testCone (ids n) (Y := prodObj R) (R := R) (π R) T) :=
  (cone_iff (over_arrows p) (Y := prodObj R) (R := R) (π R) T).mpr (cone_equiv R T)

theorem localized_sum (p : Rezk.Kan.MG.Presents (via (Fold (n+1)))) (T : (relative n).Obj) :
    Invertible (testCocone (ids n) (X := sumObj R) (R := R) (ι R) T) :=
  (cocone_iff (over_arrows p) (X := sumObj R) (R := R) (ι R) T).mpr (cocone_equiv R T)

end Derived
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
