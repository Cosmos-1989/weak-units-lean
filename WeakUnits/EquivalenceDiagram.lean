module
public import WeakUnits.ThickenedFaces
public import WeakUnits.ComponentSystems

@[expose] public section

/-! # The natural union of components containing the identity diagrams -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Thicken
open Collapse.Wreath

open Outer.UnitPaths.Globe (cutLast)
variable {X : Pre (theta (n+1))} {Y : Pre (siteCat (n+1))} {m : Nat}

open Entire (whole diagram asMor transform)
open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (saturated move_image inject_iff)
variable (q : Presents X Y)

def systemOf : ComponentSystem (whole (raised Y)) where
  part w := ((degeneracy q).val w).saturation
  closed _ := saturated _
  act {x y} f _ := move_image
    (i := (restrictPure (cutLast X)).act f) (j := (raised Y).act f)
    (f := (degeneracy q).val y) (g := (degeneracy q).val x)
    (fun t => ((degeneracy q).natural f t).symm)

abbrev spaceOf := diagram (systemOf q).space
def incl : Transform (spaceOf q) (raised Y) := transform (systemOf q).incl
def into : Transform (restrictPure (cutLast X)) (spaceOf q) :=
  ⟨fun w => inject ((degeneracy q).val w),fun f t =>
    Subtype.ext ((degeneracy q).natural f t)⟩

abbrev face (i) := (incl q).thenMap (depart Y i)

theorem faces_agree :
    (into q).thenMap (face q false) = (into q).thenMap (face q true) :=
  (shared q false).trans (shared q true).symm

theorem faces_low (x : (siteCat n).Obj) (l : low n x) : (face q false).val x = (face q true).val x := by
  cases x with
  | none => rfl
  | some x => exact congrArg (fun g => ((incl q).val (some x)).thenMap g) (coincide Y x l)

def Complete (X : Pre (theta (n+1))) :=
  ∀ x : (theta n).Obj, Pure n x → HEquiv (inject (X.act ((shrink n).val x)))

theorem into_equiv (k : Complete X) (x) : HEquiv ((into q).val x) := by
  cases x with
  | none =>
    refine HEquiv.of_trivial (TrivialFibration.of_bijective ?_ ?_)
    · intro m a
      cases a
    intro m t
    exact Empty.elim t.val
  | some x =>
    exact (inject_iff (i := Pasting.identity _) (j := q.compare.val (some ((index n).obj x)))
      (f := X.act ((shrink n).val x.val)) (g := (degeneracy q).val (some x)) (fun _ => rfl)
      ⟨Pasting.identity _,.refl _,.refl _⟩ (q.equivalence _)).mp (k x.val x.property)

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
