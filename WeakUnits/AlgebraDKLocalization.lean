module
public import WeakUnits.CompleteAlgebraInclusion

@[expose] public section

/-! # The localization of categorical algebras by completion and the literal inclusion -/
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


open Theta.Direct.Grid (Enlargement)
open Tamsamani.Coordinates.Completion (Local)

open CompleteComparison (iterated algebraPart toValues toRows agrees)

theorem completion_comparison (n : Nat) : Global (completion n) (inclusion n) where
  detects := (alternative_comparison n).detects
  reflects {X Y} f := inclusion_iff (X := X) (Y := Y) f
  unit := .join (alternative_comparison n).unit (.rev ((on_complete n).pre (completion n)))
  counit := .join (alternative_comparison n).counit (.rev ((on_complete n).post (completion n)))

theorem completion_localization (n : Nat) :
    LocalizedInverses (completion n) (inclusion n) :=
  (completion_comparison n).diagrams.localize_both (algebraic_laws n)
    (CompleteComparison.laws _) (algebraic_ids n) (CompleteComparison.ids _)

theorem completion_diagrams (n : Nat) (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (completion n))
      (Ordinary.Diagrams.post I (inclusion n)) :=
  Ordinary.Diagrams.localized I (completion_comparison n).diagrams (algebraic_laws n)
    (CompleteComparison.laws _) (algebraic_ids n) (CompleteComparison.ids _)

theorem completion_dk {X Y : (algebraic n).Obj} (f : (algebraic n).Hom X Y) :
    Diagram.DK f ↔ Labels.System.Weak ((completion n).map f) :=
  ((completion_comparison n).detects f).symm

theorem mapping_test {X Y : (algebraic n).Obj} (f : (algebraic n).Hom X Y) :
    Diagram.DK f ↔
      ∀ {T : Pre (product (n+1))}, Fold (n+1) T →
        HEquiv ((Transform.into ((assemble n).map f)) T) :=
  (assemble_iff f).trans (mapping_iff ((assemble n).obj X).property
    ((assemble n).obj Y).property ((assemble n).map f))

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
