module
public import WeakUnits.DirectSectionUnit

@[expose] public section

/-! # A representative whose object labels admit a strict map from the original algebra -/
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

namespace DirectUnit

open SegalPart (underlying)
variable (P : Inner C)

theorem accepted (M : (bundles P).Obj) : CategoryObject P (Normalize.whole M.val) := by
  have s := underlying P M.val M.property
  apply (category_iff P (Normalize.whole_reduced s)).mp
  exact (transport_bundle P (f := Normalize.lift M.val) (Normalize.lift_weak s)).mp M.property

def normalForm : RelFun (bundles P) (categories P) where
  obj M := ⟨Normalize.whole M.val,accepted P M⟩
  map f := Resolve.map (Normalize.map f)
  one M := (normalize C).one ⟨M.val,underlying P _ M.property⟩
  mul {X Y Z} f g := (normalize C).mul (a := ⟨X.val,underlying P _ X.property⟩)
    (b := ⟨Y.val,underlying P _ Y.property⟩) (c := ⟨Z.val,underlying P _ Z.property⟩) f g
  weak {M N} _ w :=
    Normalize.whole_weak (underlying P _ M.property) (underlying P _ N.property) w

def bridge : Change (asCategory P) (normalForm P) where
  val M := Resolve.map (Normalize.includeSpace M.val)
  weak M := Normalize.bridge (underlying P M.val M.property)
  natural f := Normalize.bridge_natural f

def labelUnit : Change (.identity (bundles P)) ((normalForm P).follow (asBundle P)) where
  val M := Normalize.lift M.val
  weak M := Normalize.lift_weak (underlying P M.val M.property)
  natural f := Normalize.lift_natural f

def normalizeAlgebra := (toBundle P).follow (normalForm P)

def changeTarget : Change (categoryOf P) (normalizeAlgebra P) :=
  (bridge P).before (toBundle P)

def sectionsUnit : Change (.identity (algebras P)) ((toBundle P).follow (toAlgebra P)) where
  val A := (Labels.sectionUnit (tuples C) laws ids).val A.val
  weak A := (Labels.sectionUnit (tuples C) laws ids).weak A.val
  natural f := (Labels.sectionUnit (tuples C) laws ids).natural f

def initial : Change (.identity (algebras P)) ((normalizeAlgebra P).follow (algebraOf P)) :=
  (sectionsUnit P).seq (((labelUnit P).before (toBundle P)).after (toAlgebra P))
    (algebra_laws P)

end DirectUnit
end
end WeakUnits.Theta.Positive.Rect.Algebra
