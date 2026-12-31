module
public import WeakUnits.WalkingIsomorphismAxes
public import WeakUnits.CompleteTransfer
public import WeakUnits.ThetaTopTests

@[expose] public section

/-! # An iterated boundary fibre is the hom object between two cells of the previous fibre -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary Collapse.Wreath
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
variable {C : Cat} {W : Wide C} {S : Support C} {X : Pre (wreath C)}
    {A : Boundary (restrict W.step X) Z}
variable (d : A.Good S.wreathSystem) (u : A.Pair 0)
def first : (ob (fixed d u.key)).obj 0 :=
  ⟨u.left,u.atLeft.trans (Z.constant_zero u.key).symm⟩

def last : (ob (fixed d u.key)).obj 0 :=
  ⟨u.right,u.atRight.trans (Z.constant_zero u.key).symm⟩

abbrev nested := Action.hom (fixed d u.key) (first d u) (last d u)

def flatten : Transform (nested d u) (fixed d.next u) where
  val x :=
    { app := fun t => ⟨t.val.val,by
        change (A.endpoint x).app t.val.val = A.ends.constant u _
        exact Boundary.Pair.ext (A := A)
          (congrArg Subtype.val t.property.1) (congrArg Subtype.val t.property.2)⟩
      natural := fun _ _ => Subtype.ext rfl }
  natural _ _ := Subtype.ext rfl

def nest : Transform (fixed d.next u) (nested d u) where
  val x :=
    { app := fun t => by
        have e : (A.endpoint x).app t.val = A.ends.constant u _ := t.property
        exact ⟨⟨t.val,congrArg Boundary.Pair.key e⟩,
          Subtype.ext (congrArg Boundary.Pair.left e), Subtype.ext (congrArg Boundary.Pair.right e)⟩
      natural := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  natural _ _ := Subtype.ext (Subtype.ext rfl)

def fibres_iso (x : C.Obj) :
    SimpIso ((nested d u).obj x) ((fixed d.next u).obj x) :=
  ⟨(flatten d u).val x,(nest d u).val x,fun _ => Subtype.ext (Subtype.ext rfl),
    fun _ => Subtype.ext rfl⟩

end
end WeakUnits.Theta.Positive.Outer.Axes
