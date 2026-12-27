module
public import WeakUnits.FiniteTowerLaws
public import WeakUnits.NativeClasses
public import WeakUnits.NativeBeadReading

@[expose] public section

/-! # Marking identity classes from the inside out

At a successor the inner marking is already determined. Its realization
gives the equivalence relation on arrows used to define the outer marks.
This definition precedes the existence test for weak units.
-/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {A : Layer S} {A' : Layer T} {h : d < w} {f : FaceMap S T}
open Labels (FamilyOf ClassOf atoms down Correct)
open Disks (globes)
namespace Tower

variable {N : System A.next (site n)}

def first (h : d < w) (E : FamilyOf N) (a : B) (t : String N a (susp (theta n).pt)) :=
  ∃ x : A.X a, ∃ v : Cells.Hom (atoms N) x x, Acts (atoms N) ⟨d,h⟩ rfl (ClassOf E) v ∧
    String.bead (N := N) (x := (theta n).pt) v = t

def inner (E : FamilyOf N) (a : B) (i : Fin n) (t : String N a (susp ((globes n).upper i))) :=
  let v := String.readBead N ((globes n).upper i) t
  (E v.1).has i v.2

def lift (h : d < w) (E : FamilyOf N) : FamilyOf (n := n+1) (extend h N) :=
  fun a => ⟨Fin.cases (first h E a) (inner E a)⟩

theorem restrict_lift (h : d < w) (E : FamilyOf N) : down (lift h E) = E := rfl

def marks : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    (U : Tower w S n) → FamilyOf U.system
  | _,_,_,_,.last _ => fun _ => ⟨fun i => Fin.elim0 i⟩
  | _,_,_,_,.step h _ U => lift h (marks U)

def real (U : Tower w S n) (a : B) := Realization.realize (U.marks a)

theorem complete (U : Tower w S n) (a : B) : Outer.CompleteSegal (U.real a) :=
  Realization.complete _

def label (U : Tower w S n) (a : B) : Mor (U.nerve a) (restrict (site n) (U.real a)) :=
  Realization.insert (U.marks a)

theorem lower (U : Tower w A.next n) : down (n := n) (N := U.system) (h := h)
    (step h A U).marks = U.marks := rfl

end Tower
end Native
end
end WeakUnits.Cells
