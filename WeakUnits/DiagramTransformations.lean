module
public import WeakUnits.DiagramProductInverses

@[expose] public section

/-! # Currying and uncurrying all transformations and their markings -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

variable {A B : RelFun J (category I C)}

abbrev rowArrow (t : Arrow A B) (x : J.Obj) : Arrow (atRow A x) (atRow B x) := t.app x

theorem outer_square (t : Arrow A B) {x y : J.Obj} (f : J.Hom x y) (i : I.Obj) :
    C.mul ((along A f).app i) ((rowArrow t y).app i) =
    C.mul ((rowArrow t x).app i) ((along B f).app i) :=
  congrArg (fun a : Arrow (atRow A x) (atRow B y) => a.app i) (t.natural f)

theorem square_diagonal (t : Arrow A B) {x y : J.Obj} {i k : I.Obj}
    (f : J.Hom x y) (g : I.Hom i k) :
    C.mul (diagonal A f g) ((rowArrow t y).app k) =
    C.mul ((rowArrow t x).app i) (diagonal B f g) := by
  unfold diagonal
  rw [C.assoc,(rowArrow t y).natural,← C.assoc,outer_square,C.assoc]

def flatten (t : Arrow A B) : Arrow (uncurry A) (uncurry B) where
  app x := (rowArrow t x.1).app x.2
  natural f := square_diagonal t f.1 f.2

def inverse (J I : Relative.{0,0}) (C : Relative.{1,0}) :
    RelFun (category J (category I C)) (category (product J I) C) where
  obj A := uncurry A
  map f := flatten f
  one _ := rfl
  mul _ _ := rfl
  weak _ h x := h x.1 x.2

theorem left (J I : Relative.{0,0}) (C : Relative.{1,0}) :
    (transpose J I C).follow (inverse J I C) = RelFun.identity _ := by
  apply same_functor uncurry_curry
  intro P Q f
  exact Arrow.same (f := flatten (byRows f)) (g := f)
    (uncurry_curry P) (uncurry_curry Q) (fun _ => HEq.rfl)

theorem right (J I : Relative.{0,0}) (C : Relative.{1,0}) :
    (inverse J I C).follow (transpose J I C) = RelFun.identity _ := by
  apply same_functor curry_uncurry
  intro P Q f
  exact Arrow.same (f := byRows (flatten f)) (g := f)
    (curry_uncurry P) (curry_uncurry Q) (fun x =>
      Arrow.same (f := (flatten f).pre (row I x)) (g := rowArrow f x)
        (same_row P x) (same_row Q x) (fun _ => HEq.rfl))

end
end WeakUnits.Ordinary.Diagrams
