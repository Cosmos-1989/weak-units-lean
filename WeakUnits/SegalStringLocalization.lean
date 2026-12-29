module
public import WeakUnits.AdmissibleStringSystems
public import WeakUnits.GlobalFullSubcategories

@[expose] public section

/-! # The relative equivalence on Segal families and algebras, with inner hom constraints -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

open Theta.Direct.Grid (Global)
open Coreflection (full full_laws)
variable (P : Inner C)

def bundles := full (Bisimplex.Total.Families.families (tuples C)) (IsBundle P)
def algebras := full (Labels.labelled (tuples C)) (IsAlgebra P)

theorem stable : Global.Stable (J := Labels.labelled (tuples C)) (IsAlgebra P) :=
  fun _ h => Diagram.transport P h

def toAlgebra : RelFun (bundles P) (algebras P) :=
  Global.restrict (sections C) (Global.forwards _ (check_fibres P))

def toBundle : RelFun (algebras P) (bundles P) :=
  Global.restrict (total C) ((comparison C).backwards (stable P) (check_fibres P))

theorem segal_comparison : Global (toAlgebra P) (toBundle P) :=
  (comparison C).restrict_test (stable P) (check_fibres P)

theorem bundle_laws : Rezk.WeakLaws (bundles P) :=
  full_laws _ _ (Family.laws (tuples C) laws)

theorem algebra_laws : Rezk.WeakLaws (algebras P) :=
  full_laws _ _ (Labels.laws (tuples C) laws)

theorem bundle_ids : Rezk.Kan.MG.Ids (bundles P) :=
  Global.full_ids _ (Family.ids (tuples C) ids)

theorem algebra_ids : Rezk.Kan.MG.Ids (algebras P) :=
  Global.full_ids _ (Labels.ids (tuples C) ids)

theorem segal_localization : LocalizedInverses (toAlgebra P) (toBundle P) :=
  (segal_comparison P).diagrams.localize_both (bundle_laws P) (algebra_laws P)
    (bundle_ids P) (algebra_ids P)

theorem segal_on_diagrams (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (toAlgebra P))
      (Ordinary.Diagrams.post I (toBundle P)) :=
  Ordinary.Diagrams.localized I (segal_comparison P).diagrams (bundle_laws P)
    (algebra_laws P) (bundle_ids P) (algebra_ids P)

end
end WeakUnits.Theta.Positive.Rect.Algebra
