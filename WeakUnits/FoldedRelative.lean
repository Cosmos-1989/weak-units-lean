module
public import WeakUnits.AxisMorphisms
public import WeakUnits.TamRecLocalization

@[expose] public section

/-! # Relative categories of complete models with a pointwise invariant property -/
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

def diagrams (P : Pre C → Prop) : Relative.{1,0} where
  Obj := {X : Pre C // P X}
  Hom X Y := Transform X.val Y.val
  one _ := Transform.id _
  mul f g := f.thenMap g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ t, HEquiv (f.val t)

theorem closed_diagrams (P : Pre C → Prop) : Closed (diagrams P) :=
  fun h k t => (h t).comp (k t)

/-- A full subcategory of complete models closed under pointwise equivalence. -/
structure Class (n : Nat) where
  contains : Pre (theta n) → Prop
  complete : ∀ {X}, contains X → CompleteSegal X
  stable : ∀ {X Y}, contains X → CompleteSegal Y → ∀ p : Transform X Y,
    (∀ t, HEquiv (p.val t)) → contains Y

def all (n : Nat) : Class n :=
  ⟨CompleteSegal,id,fun _ k _ _ => k⟩

namespace Class
variable (P : Class n)

def member (U : Pre (product n)) := Fold n U ∧ P.contains (extension U)
abbrev source := diagrams P.contains
abbrev target := diagrams P.member

theorem send (h : P.contains X) : P.member (model X) :=
  ⟨model_fold (P.complete h),P.stable h (model_fold (P.complete h)).extend
    (unit X) (unit_equiv (P.complete h))⟩

theorem forward_closed (h : P.member U) (l : InjectiveFibrant Z)
    (p : Transform U Z) (w : ∀ t, HEquiv (p.val t)) : P.member Z := by
  have k := forward h.1.extend l ((evaluation U).thenMap p) (fun t => (h.1.counit t).comp (w t))
  exact ⟨k,P.stable h.2 k.extend (fromAxis p) ((extension_iff h.1 k p).mpr w)⟩

def toFold : RelFun P.source P.target where
  obj x := ⟨model x.val,P.send x.property⟩
  map f := toAxis f
  one _ := rfl
  mul _ _ := rfl
  weak {x y} f := (model_iff (P.complete x.property) (P.complete y.property) f).mpr

def fromFold : RelFun P.target P.source where
  obj x := ⟨extension x.val,x.property.2⟩
  map f := fromAxis f
  one _ := fromAxis_id _
  mul f g := fromAxis_comp f g
  weak {x y} f := (extension_iff x.property.1 y.property.1 f).mpr

def resolution : RelFun P.target P.target where
  obj x := ⟨fibrantModel x.val,P.forward_closed x.property
    (replace_fibrant (fun _ => object_kan x.property.1.injective _)) (replace _) (replace_equiv _)⟩
  map f := fibrantMap f
  one _ := rfl
  mul _ _ := rfl
  weak f w t := (replace_iff f t).mpr (w t)

end Class
end Multi
end
end Rect

end Positive
end WeakUnits.Theta
