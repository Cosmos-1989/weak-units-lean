module
public import WeakUnits.HomsDetermineRows
public import WeakUnits.CategoricalAlgebraLocalization
public import WeakUnits.WeakComponentRetract

@[expose] public section

/-! # The space of equivalence arrows from the two inverse witnesses -/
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

open Pasting (WeakMap KanTest Sub)
open Prolong.Full (axis identityAt side AxisComplete axis_transport axis_natural)
namespace Inverses
open Pasting.ComponentsOf (Closed Preserves cut image_zero saturated move_image)
open OverConstant.Outer (source source_identity)
open Strings (endpoints)

abbrev firstPair (X : Pre (delta C)) := side X 0 2 (by decide) (by decide)
abbrev lastPair (X : Pre (delta C)) := side X 1 3 (by decide) (by decide)
abbrev middle (X : Pre (delta C)) := side X 1 2 (by decide) (by decide)

def Witness (X : Pre (delta C)) (t : (axis X 3).obj 0) :=
  (identityAt X).saturation.has ((firstPair X).app t) ∧
    (identityAt X).saturation.has ((lastPair X).app t)

/-- The union of the components of middle arrows in strings with
both consecutive binary composites in identity components. -/
def arrows (X : Pre (delta C)) : Sub (axis X 1) where
  has y := ∃ t, Witness X t ∧
    (axis X 1).cls ((middle X).app t) = (axis X 1).quotient.app y
  stable u := fun ⟨t,h,e⟩ => ⟨t,h,e.trans ((axis X 1).quotient.natural u _).symm⟩

theorem closed (X : Pre (delta C)) : Closed (arrows X) :=
  fun e ⟨t,h,a⟩ => ⟨t,h,a.trans e⟩

def triple (X : Pre (delta C)) : Map (axis X 0) (axis X 3) :=
  X.act (Pasting.Graph.collapse 3,C.unit C.pt)

theorem triple_side (t : (axis X 0).obj k) (i j : Nat) (h : i ≤ j) (l : j ≤ 3) :
    (side X i j h l).app ((triple X).app t) = (identityAt X).app t :=
  (X.comp (x := (1,C.pt)) (y := (3,C.pt)) (z := (0,C.pt))
    (endpoints i j h l,C.unit C.pt) (Pasting.Graph.collapse 3,C.unit C.pt) t).trans
    (congrArg (fun u => (X.act (x := (1,C.pt)) (y := (0,C.pt)) u).app t)
      (Prod.ext rfl (C.left (C.unit C.pt))))

theorem unit_components (x : (axis X 1).obj k) (h : (identityAt X).saturation.has x) :
    (arrows X).has x := by
  obtain ⟨z,e⟩ := Pasting.ComponentsOf.image_at h
  refine ⟨(triple X).app z,⟨?_,?_⟩,?_⟩
  · rw [triple_side]
    exact (identityAt X).sat z
  · rw [triple_side]
    exact (identityAt X).sat z
  · rw [triple_side]
    exact e

def unit (X : Pre (delta C)) : Map (axis X 0) (arrows X).toSimp :=
  ⟨fun z => ⟨_,unit_components _ ((identityAt X).sat z)⟩,
    fun u z => Subtype.ext ((identityAt X).natural u z)⟩

def src (X : Pre (delta C)) : Map (arrows X).toSimp (axis X 0) :=
  (arrows X).incl.thenMap (source X)

theorem unit_src (X : Pre (delta C)) :
    (unit X).thenMap (src X) = Pasting.identity _ := source_identity X

end Inverses
end
end WeakUnits.Theta.Positive.Rect.Algebra
