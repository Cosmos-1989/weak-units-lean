module
public import WeakUnits.RelativeDiagramProduct

@[expose] public section

/-! # Reading a marked product diagram one row at a time -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

variable {A B : RelFun (product J I) C}

def move (A : RelFun (product J I) C) {x y : J.Obj} (f : J.Hom x y) :
    Arrow ((row I x).follow A) ((row I y).follow A) where
  app i := A.map ((column J i).map f)
  natural := by
    intro i k g
    exact (A.mul _ _).symm.trans
      ((congrArg A.map (exchange (J := J) (I := I) f g)).trans (A.mul _ _))

def curry (A : RelFun (product J I) C) : RelFun J (category I C) where
  obj x := (row I x).follow A
  map f := move A f
  one x := Arrow.ext fun i => A.one (x,i)
  mul f g := Arrow.ext fun i =>
    (congrArg A.map ((column J i).mul f g)).trans (A.mul _ _)
  weak f h i := A.weak _ ((column J i).weak f h)

def byRows (a : Arrow A B) : Arrow (curry A) (curry B) where
  app x := a.pre (row I x)
  natural f := Arrow.ext fun i => a.natural ((column J i).map f)

def transpose (J I : Relative.{0,0}) (C : Relative.{1,0}) :
    RelFun (category (product J I) C) (category J (category I C)) where
  obj A := curry A
  map f := byRows f
  one _ := rfl
  mul _ _ := rfl
  weak _ h x i := h (x,i)

def curryChange (t : Change A B) : Change (curry A) (curry B) where
  val x := ⟨fun i => t.val (x,i),fun g => t.natural ((row I x).map g)⟩
  weak x i := t.weak (x,i)
  natural f := Arrow.ext fun i => t.natural ((column J i).map f)

theorem curryZigzag (h : Zigzag A B) : Zigzag (curry A) (curry B) := by
  induction h with
  | step t => exact .step (curryChange t)
  | refl => exact .refl _
  | rev _ a => exact .rev a
  | join _ _ a b => exact .join a b

theorem currySpan (h : DiagramSpan A B) : DiagramSpan (curry A) (curry B) := by
  obtain ⟨M,⟨a⟩,⟨b⟩⟩ := h
  exact ⟨curry M,⟨curryChange a⟩,⟨curryChange b⟩⟩

end
end WeakUnits.Ordinary.Diagrams
