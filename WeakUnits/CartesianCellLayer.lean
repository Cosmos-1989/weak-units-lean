module
public import WeakUnits.CellLevel

@[expose] public section

/-! # The pullback of two cell layers over a common boundary map -/
namespace WeakUnits.Cells.BaseChange
open Theta.Indexed.Bundle (Total move packed)
open Step (nextMap)
variable {R S T U : Type} {d : Nat} {F : Signature R d} {G : Signature S d}
    {H : Signature T d} {K : Signature U d}
    {W : Layer F} {X : Layer G} {Y : Layer H} {Z : Layer K}
    {l : FaceMap F G} {r : FaceMap F H} {f : FaceMap G K} {g : FaceMap H K}

variable {A B : Layer F} {s : FaceMap F K}

/-- Matching pairs, with strict compositions taken separately in the two factors. -/
def pairs (p : Step s A Z) (q : Step s B Z) : Layer F where
  X a := {c : A.X a × B.X a // p.val a c.1 = q.val a c.2}
  op := by
    intro i a b c h x y
    refine ⟨(A.op h x.val.1 y.val.1,B.op h x.val.2 y.val.2),?_⟩
    refine (p.mult h _ _).trans (Eq.trans ?_ (q.mult h _ _).symm)
    change Z.op (s.joint h) (p.val _ x.val.1) (p.val _ y.val.1) =
      Z.op (s.joint h) (q.val _ x.val.2) (q.val _ y.val.2)
    rw [x.property,y.property]
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ e k h j x y z
      exact Subtype.ext (Prod.ext (A.laws.1 e k h j _ _ _) (B.laws.1 e k h j _ _ _))
    · intro _ _ _ _ _ _ _ _ _ _ _ ij a b c e f g x y z w
      exact Subtype.ext (Prod.ext (A.laws.2 ij a b c e f g _ _ _ _)
        (B.laws.2 ij a b c e f g _ _ _ _))

def left (p : Step s A Z) (q : Step s B Z) : Step (FaceMap.ident F) (pairs p q) A :=
  ⟨fun _ t => t.val.1,fun _ _ _ => rfl⟩

def right (p : Step s A Z) (q : Step s B Z) : Step (FaceMap.ident F) (pairs p q) B :=
  ⟨fun _ t => t.val.2,fun _ _ _ => rfl⟩

theorem commute (p : Step s A Z) (q : Step s B Z) :
    ((left p q).seq p).pack = ((right p q).seq q).pack :=
  congrArg Step.pack (Step.ext fun _ t => t.property)

end WeakUnits.Cells.BaseChange
