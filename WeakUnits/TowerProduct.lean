module
public import WeakUnits.CellMorphisms

@[expose] public section

/-! # Products of strict towers over a common family of boundaries -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

def pair (f : FaceMap R S) (g : FaceMap R T) (A : Layer S) (L : Layer T) : Layer R where
  X a := A.X (f.map a) × L.X (g.map a)
  op p x y := (A.op (f.joint p) x.1 y.1,L.op (g.joint p) x.2 y.2)
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ a b c e x y z
      exact Prod.ext (A.laws.1 (f.joint a) (f.joint b) (f.joint c) (f.joint e) _ _ _)
        (L.laws.1 (g.joint a) (g.joint b) (g.joint c) (g.joint e) _ _ _)
    intro _ _ _ _ _ _ _ _ _ _ _ ij a b c e l m x y z v
    exact Prod.ext (A.laws.2 ij (f.joint a) (f.joint b) (f.joint c) (f.joint e)
      (f.joint l) (f.joint m) _ _ _ _) (L.laws.2 ij (g.joint a) (g.joint b)
      (g.joint c) (g.joint e) (g.joint l) (g.joint m) _ _ _ _)

def first (f : FaceMap R S) (g : FaceMap R T) (A : Layer S) (L : Layer T) :
    Step f (pair f g A L) A := ⟨fun _ x => x.1,fun _ _ _ => rfl⟩

def second (f : FaceMap R S) (g : FaceMap R T) (A : Layer S) (L : Layer T) :
    Step g (pair f g A L) L := ⟨fun _ x => x.2,fun _ _ _ => rfl⟩

structure Cone (f : FaceMap R S) (g : FaceMap R T) (U : Tower w S n) (V : Tower w T n) where
  obj : Tower w R n
  fst : Strict f obj U
  snd : Strict g obj V

def product (f : FaceMap R S) (g : FaceMap R T) (U : Tower w S n) (V : Tower w T n) :
    Cone f g U V := by
  induction U generalizing C D with
  | last A =>
    cases V with
    | last L => exact ⟨.last (pair f g A L),.last (first f g A L),.last (second f g A L)⟩
  | step h A U ih =>
    cases V with
    | step _ L V =>
      let Q := ih (first f g A L).next (second f g A L).next V
      exact ⟨.step h (pair f g A L) Q.obj,.step _ Q.fst,.step _ Q.snd⟩

end
end WeakUnits.Cells.Native.Tower.Tensor
