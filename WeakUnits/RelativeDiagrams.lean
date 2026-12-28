module
public import WeakUnits.SingleRefinement

@[expose] public section

/-! # The relative category of diagrams on a marked index -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

/-- Arrows need not be weak. Their components determine whether they are marked. -/
structure Arrow (A B : RelFun I C) where
  app : ∀ x, C.Hom (A.obj x) (B.obj x)
  natural : ∀ {x y} (f : I.Hom x y), C.mul (A.map f) (app y) = C.mul (app x) (B.map f)

namespace Arrow
variable {A B U : RelFun I C}

theorem ext {a b : Arrow A B} (h : ∀ x, a.app x = b.app x) : a = b := by
  cases a
  cases b
  congr 1
  exact funext h

def identity (A : RelFun I C) : Arrow A A where
  app x := C.one (A.obj x)
  natural _ := (C.right _).trans (C.left _).symm

def comp (a : Arrow A B) (b : Arrow B U) : Arrow A U where
  app x := C.mul (a.app x) (b.app x)
  natural f := by
    rw [← C.assoc,a.natural,C.assoc,b.natural,← C.assoc]

def post (a : Arrow A B) (F : RelFun C D) : Arrow (A.follow F) (B.follow F) where
  app x := F.map (a.app x)
  natural f := (F.mul _ _).symm.trans ((congrArg F.map (a.natural f)).trans (F.mul _ _))

def pre (a : Arrow A B) (g : RelFun J I) : Arrow (g.follow A) (g.follow B) where
  app x := a.app (g.obj x)
  natural f := a.natural (g.map f)

end Arrow

def category (I : Relative.{0,0}) (C : Relative.{1,0}) : Relative.{1,0} where
  Obj := RelFun I C
  Hom := Arrow
  one := Arrow.identity
  mul := Arrow.comp
  left _ := Arrow.ext fun _ => C.left _
  right _ := Arrow.ext fun _ => C.right _
  assoc _ _ _ := Arrow.ext fun _ => C.assoc _ _ _
  weak a := ∀ x, C.weak (a.app x)

theorem laws (h : Rezk.WeakLaws C) : Rezk.WeakLaws (category I C) where
  compose u v x := h.compose (u x) (v x)
  cancel v w x := h.cancel (v x) (w x)

theorem ids (h : ∀ x, C.weak (C.one x)) (A : (category I C).Obj) :
    (category I C).weak ((category I C).one A) := fun _ => h _

def post (I : Relative.{0,0}) (F : RelFun C D) :
    RelFun (category I C) (category I D) where
  obj A := RelFun.follow A F
  map a := Arrow.post a F
  one _ := Arrow.ext fun _ => F.one _
  mul _ _ := Arrow.ext fun _ => F.mul _ _
  weak _ h x := F.weak _ (h x)

def pre (C : Relative.{1,0}) (g : RelFun J I) :
    RelFun (category I C) (category J C) where
  obj A := g.follow A
  map a := Arrow.pre a g
  one _ := rfl
  mul _ _ := rfl
  weak _ h x := h (g.obj x)

def evaluate (C : Relative.{1,0}) (x : I.Obj) : RelFun (category I C) C where
  obj A := (A : RelFun I C).obj x
  map a := Arrow.app a x
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h x

end
end WeakUnits.Ordinary.Diagrams
