module
public import WeakUnits.CompleteByBoundary

@[expose] public section

/-! # For a pair of cells the next strict fibre agrees with the ordinary hom presheaf -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary Collapse.Wreath
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
variable {C : Cat} {W : Wide C} {S : Support C} {X : Pre (wreath C)}
    {A : Boundary (restrict W.step X) Z}
variable (d : A.Good S.wreathSystem) (u : A.Pair 0)
def namePair : Transform (Action.hom X u.left u.right) (fixed d.next u) where
  val x :=
    { app := fun t => ⟨t.val,by
        change (A.endpoint x).app t.val = A.ends.constant u _
        exact Boundary.Pair.ext (A := A) t.property.1 t.property.2⟩
      natural := fun _ _ => Subtype.ext rfl }
  natural _ _ := Subtype.ext rfl

def forgetPair : Transform (fixed d.next u) (Action.hom X u.left u.right) where
  val x :=
    { app := fun t => by
        have e : (A.endpoint x).app t.val = A.ends.constant u _ := t.property
        exact ⟨t.val,congrArg Boundary.Pair.left e,congrArg Boundary.Pair.right e⟩
      natural := fun _ _ => Subtype.ext rfl }
  natural _ _ := Subtype.ext rfl

def pair_iso (x : C.Obj) :
    SimpIso ((Action.hom X u.left u.right).obj x) ((fixed d.next u).obj x) :=
  ⟨(namePair d u).val x,(forgetPair d u).val x,fun _ => Subtype.ext rfl,
    fun _ => Subtype.ext rfl⟩

theorem inner_fibre {T : Pre (theta (n+1))} {B : Boundary (restrict (site (n+1)) T) Z}
    (g : B.Good (thetaSystem (n+1))) (l : B.LiftsOver)
    (p : B.Pair 0) (h : CompleteSegal (n := n) (Action.hom T p.left p.right)) :
    CompleteSegal (n := n) (fixed g.next p) :=
  ⟨fixed_segal g.next (l.next g) p,
    Total.transfer h.complete (good h.fibrant _) (fixed_good g.next p) (namePair g p)
      (fun x => HEquiv.of_iso (pair_iso g p x))⟩

end
end WeakUnits.Theta.Positive.Outer.Axes
