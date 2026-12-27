module
public import WeakUnits.EquivalentGlobeCells
public import WeakUnits.TransportIdentities

@[expose] public section

/-! # The two face maps on equivalence components form a fibration -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
variable (r : Disks.Pair n)
variable {X : Pre (theta n)} {Y : Pre (siteCat n)} {m : Nat}

open Pasting (Over KanFibration)
variable {B : Simp} (p : Map (Y.obj (small r)) B)

variable (h : SameBoundary r p)
variable (q : Presents X Y)

abbrev faceSpace : Over B := ⟨Y.obj (small r),p⟩
abbrev cellSpace : Over B := ⟨(invertible r q).toSimp,(endAt r q false).thenMap p⟩

def first : Over.Hom (cellSpace r p q) (faceSpace r p) := ⟨endAt r q false,fun _ => rfl⟩
def last (h : SameBoundary r p) : Over.Hom (cellSpace r p q) (faceSpace r p) :=
  ⟨endAt r q true,fun x => (parallel r p h ((projection r Y).app x.val)).symm⟩

abbrev both (h : SameBoundary r p) := Over.paired (first r p q) (last r p q h)

theorem both_kan (h : SameBoundary r p) : KanFibration (both r p q h) :=
  Pasting.ComponentsOf.fibration (Pasting.ComponentsOf.saturated (image r q))
    (paired_kan r p h q.fibrant)

open Pasting.Arc (Rel)

theorem both_rel (h : SameBoundary r p) {x y : (invertible r q).toSimp.obj 0}
    (l : Rel (projection r Y) x.val y.val) : Rel (both r p q h) x y := by
  obtain ⟨a,g,t,z⟩ := Rel.compress (evaluate_fib q.fibrant _) l
  have m : (invertible r q).has a :=
    Pasting.ComponentsOf.saturated (image r q) (((congrArg (Y.obj (large r)).quotient.app g).symm).trans
      ((Y.obj (large r)).quotient.natural (Pasting.Cylinder.const 0 0) a)) x.property
  obtain ⟨v,e⟩ := z
  exact Components.Path.step ⟨⟨a,m⟩,Subtype.ext g,Subtype.ext t,(read r p h).app v,
    (congrArg (read r p h).app e).trans ((read r p h).natural _ _)⟩

end Fold

end
end WeakUnits.Theta.Positive.PureSite
