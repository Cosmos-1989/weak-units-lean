module
public import Std

@[expose] public section

/-!
# Relative diagram categories

The small diagram argument of §13 applies again to an entire category
of diagrams. The two indices may carry unrelated classes of weak arrows.
The right comparison has to be global, while the left comparison may
depend on the diagram.
-/
namespace WeakUnits.Ordinary
universe u v w z
structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)
structure Fun (C : Category.{u,v}) (D : Category.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  one : ∀ a, map (C.one a) = D.one (obj a)
  mul : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.mul f g) = D.mul (map f) (map g)
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop
structure RelFun (C : Relative.{u,v}) (D : Relative.{w,z})
    extends Fun C.toCategory D.toCategory where
  weak : ∀ {a b} (f : C.Hom a b), C.weak f → D.weak (map f)
variable {C : Relative.{u,v}} {D : Relative.{w,z}}
def RelFun.identity (C : Relative) : RelFun C C :=
  ⟨⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl⟩, fun _ w => w⟩
def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E :=
  ⟨⟨fun x => G.obj (F.obj x), fun f => G.map (F.map f),
    fun x => by rw [F.one,G.one], fun f g => by rw [F.mul,G.mul]⟩,
    fun f h => G.weak _ (F.weak f h)⟩
end WeakUnits.Ordinary
namespace WeakUnits.Ordinary
universe u v w z
variable {C D E : Relative.{1,0}} {I : Relative.{u,v}}
noncomputable section
structure Change (u v : RelFun I C) where
  val : ∀ x, C.Hom (u.obj x) (v.obj x)
  weak : ∀ x, C.weak (val x)
  natural : ∀ {x y} (f : I.Hom x y), C.mul (u.map f) (val y) = C.mul (val x) (v.map f)
inductive Zigzag : RelFun I C → RelFun I C → Prop
  | step {u v} : Change u v → Zigzag u v
  | refl (u) : Zigzag u u
  | rev {u v} : Zigzag u v → Zigzag v u
  | join {u v w} : Zigzag u v → Zigzag v w → Zigzag u w
def OnDiagrams (F : RelFun C C) : Prop := ∀ (I : Relative.{0,0}) (u : RelFun I C), Zigzag u (u.follow F)
def DiagramInverses (F : RelFun C D) (G : RelFun D C) : Prop :=
  OnDiagrams (F.follow G) ∧ Zigzag (.identity D) (G.follow F)
end
end WeakUnits.Ordinary

namespace WeakUnits.Ordinary
noncomputable section
variable {I : Relative.{0,0}} {C : Relative.{1,0}}

def DiagramSpan (A B : RelFun I C) : Prop :=
  ∃ M : RelFun I C, Nonempty (Change M A) ∧ Nonempty (Change M B)

def SingleRefinement (C : Relative.{1,0}) : Prop :=
  ∀ {I : Relative.{0,0}} {A B : RelFun I C}, Zigzag A B → DiagramSpan A B

end
end WeakUnits.Ordinary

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

def post (I : Relative.{0,0}) (F : RelFun C D) :
    RelFun (category I C) (category I D) where
  obj A := RelFun.follow A F
  map a := Arrow.post a F
  one _ := Arrow.ext fun _ => F.one _
  mul _ _ := Arrow.ext fun _ => F.mul _ _
  weak _ h x := F.weak _ (h x)

/-- Families over a second small category have one common refinement
which is strict and natural in both variables. -/
theorem refinement (I : Relative.{0,0}) (h : SingleRefinement C) :
    SingleRefinement (category I C) := by sorry

/-- Postcomposition gives an inverse pair with the same quantifiers
for all small diagrams in the functor category. -/
theorem inverses (I : Relative.{0,0}) {F : RelFun C D} {G : RelFun D C}
    (h : DiagramInverses F G) : DiagramInverses (post I F) (post I G) := by sorry

end
end WeakUnits.Ordinary.Diagrams
