module
public import WeakUnits.NativeLayers
public import WeakUnits.Detection

@[expose] public section

/-! # The ordinary truncation restricted to one boundary -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace Slice

def signature (d : Nat) : Signature Unit d directions where
  P _ _ _ _ := False
  below h := False.elim h
  unique h := False.elim h
  triple h := False.elim h
  rect _ h := False.elim h

def atWall (S : Signature B d directions) (a : B) : FaceMap (signature (directions := directions) d) S :=
  ⟨fun _ => a,fun h => False.elim h⟩

abbrev nodes (A : Layer S) (a : B) := (atWall S a).pull A

def projection (A : Layer S) (a : B) : Step (atWall S a) (nodes A a) A :=
  ⟨fun _ => id, fun _ _ _ => rfl⟩

abbrev localLayer (L : Layer A.next) (a : B) := (projection A a).next.pull L

def restriction {L : Layer A.next} (a : B) (R : Parallel L) : Parallel (localLayer L a) :=
  fun b => R ((projection A a).next.map b)

theorem restrict_acts {L : Layer A.next} (R : Parallel L) (hi : i.val = d)
    {x : A.X a} (t : Cells.Hom L x x) :
    Acts (localLayer L a) i hi (restriction a R) (a := ()) (x := x) t ↔
      Acts L i hi R t := Iff.rfl

theorem restrict_adjacent {L : Layer A.next} (R : Parallel L) (hi : i.val = d)
    (x y : A.X a) :
    Adjacent (localLayer L a) i hi (restriction a R) () x y ↔
      Adjacent L i hi R a x y := Iff.rfl

end Slice

end Native
end
end WeakUnits.Cells
