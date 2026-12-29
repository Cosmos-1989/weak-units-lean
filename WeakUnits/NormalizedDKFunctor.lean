module
public import WeakUnits.NormalizedCategoryObject

@[expose] public section

/-! # Normalizing objects as a functor of Dwyer–Kan relative categories -/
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

open CompleteComparison (algebraPart iterated toRows toValues)
open DwyerKan (categoryTests algebraTests algebraic relative inclusion assemble extract
  comparisonDK algebraic_laws)
open Theta.Direct.Grid (Enlargement)

theorem normalized_test (n : Nat) {X Y : (algebraic n).Obj} (f : (algebraic n).Hom X Y) :
    (categoryTests n).test ((normalizeAlgebra (iterated n)).map f) ↔
      (algebraic n).weak f :=
  ((changeTarget (iterated n)).detection (P := categoryTests n) f).symm.trans
    ((comparisonDK n).reflects f)

def associated (n : Nat) : RelFun (algebraic n) (relative n) :=
  Enlargement.lift (algebraTests _) (categoryTests n) (normalizeAlgebra (iterated n))
    (fun f => (normalized_test n f).mpr)

def comparison (n : Nat) : Change (assemble n) (associated n) where
  val A := (changeTarget (iterated n)).val A
  weak A := (categoryTests n).contains ((changeTarget (iterated n)).weak A)
  natural f := (changeTarget (iterated n)).natural f

def beforeCompletion (n : Nat) : Change (.identity (algebraic n))
    ((associated n).follow (extract n)) where
  val A := (initial (iterated n)).val A
  weak A := (algebraTests _).contains ((initial (iterated n)).weak A)
  natural f := (initial (iterated n)).natural f

theorem comparison_global (n : Nat) : Global (associated n) (extract n) where
  detects f := normalized_test n f
  reflects := (comparisonDK n).detects
  unit := .step (beforeCompletion n)
  counit := .join (comparisonDK n).unit ((Zigzag.step (comparison n)).pre (extract n))

end DirectUnit
end
end WeakUnits.Theta.Positive.Rect.Algebra
