module
public import WeakUnits.FoldedRelative

@[expose] public section

/-! # Localizations and vertical homotopies for the comparison of complete models -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)
variable {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) K}
    {B : Boundary (restrict (site n) Y) L}

namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
variable {U Z : Pre (product n)}

open Ordinary (RelFun Relative)
open Ordinary Rezk
open Tamsamani.Recursive (Closed homotopyLeg)

open Coreflection (VerticalHomotopy)
namespace Class
variable (P : Class n)

def toLeg (K : Edge P.source → Prop) :
    Leg (Ordinary.restrict (.identity _) K) (Ordinary.restrict (P.toFold.follow P.fromFold) K) where
  atObj X := unit X.val
  we X := unit_equiv (P.complete X.property)
  square e _ := unit_natural e.arrow

def middleLeg (K : Edge P.target → Prop) :
    Leg (Ordinary.restrict (.identity _) K) (Ordinary.restrict P.resolution K) where
  atObj X := replace X.val
  we X := replace_equiv X.val
  square e _ := (Row.replace_natural e.arrow).symm

def fromLeg (K : Edge P.target → Prop) :
    Leg (Ordinary.restrict (P.fromFold.follow P.toFold) K) (Ordinary.restrict P.resolution K) where
  atObj X := fibrantMap (evaluation X.val)
  we X t := (replace_iff _ t).mpr (X.property.1.counit t)
  square e _ := evaluation_natural e.arrow

theorem source_chain : NaturalChain (.identity P.source) (P.toFold.follow P.fromFold) :=
  .step (P.toLeg _)

theorem target_chain : NaturalChain (.identity P.target) (P.fromFold.follow P.toFold) :=
  .join (.step (P.middleLeg _)) (.rev (.step (P.fromLeg _)))

theorem ordinary : Ordinary.Equivalence P.toFold.induced :=
  ordinary_comparison _ _ (fun _ => .step (P.toLeg _)) P.target_chain.global

theorem ordinary_inverse : Ordinary.Equivalence P.fromFold.induced :=
  ordinary_comparison _ _
    (fun _ => .join (.step (P.middleLeg _)) (.rev (.step (P.fromLeg _)))) P.source_chain.global

theorem bisimplicial :
    Nonempty (VerticalHomotopy (Tamsamani.Hom.id _)
      ((nerveMap P.toFold).comp (nerveMap P.fromFold))) ∧
    Nonempty (VerticalHomotopy (Tamsamani.Hom.id _) (nerveMap P.resolution)) ∧
    Nonempty (VerticalHomotopy ((nerveMap P.fromFold).comp (nerveMap P.toFold))
      (nerveMap P.resolution)) :=
  ⟨⟨homotopyLeg (closed_diagrams _) (P.toLeg _)⟩,
    ⟨homotopyLeg (closed_diagrams _) (P.middleLeg _)⟩,
    ⟨homotopyLeg (closed_diagrams _) (P.fromLeg _)⟩⟩

end Class
end Multi
end
end Rect

end Positive
end WeakUnits.Theta
