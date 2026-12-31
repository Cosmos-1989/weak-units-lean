module
public import Std

@[expose] public section

/-!
# Ordinary categories, localization and word selectors
The finite and global zigzag hypotheses are explicit. Applying these tests
to the specific models of §15 requires further geometric constructions.
-/
namespace WeakUnits.Ordinary
universe u v w z

/-- A category with composition in execution order. -/
structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)

/-- An identity and composition preserving map. -/
structure Fun (C : Category.{u,v}) (D : Category.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  one : ∀ a, map (C.one a) = D.one (obj a)
  mul : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.mul f g) = D.mul (map f) (map g)

/-- A pair of mutually inverse arrows. -/
structure Iso (C : Category) (x y : C.Obj) where
  to : C.Hom x y
  inv : C.Hom y x
  unit : C.mul to inv = C.one x
  counit : C.mul inv to = C.one y

/-- A category with marked arrows. Saturation is unnecessary here. -/
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop

/-- A functor preserving the designated weak arrows. -/
structure RelFun (C : Relative.{u,v}) (D : Relative.{w,z})
    extends Fun C.toCategory D.toCategory where
  weak : ∀ {a b} (f : C.Hom a b), C.weak f → D.weak (map f)

namespace Relative
variable (C : Relative.{u,v})

/-- Parenthesized words with specified endpoints. -/
inductive Word : C.Obj → C.Obj → Type (max u v)
  | arrow {a b} (f : C.Hom a b) : Word a b
  | undo {a b} (f : C.Hom a b) (w : C.weak f) : Word b a
  | join {a b c} (p : Word a b) (q : Word b c) : Word a c

/-- The congruence imposing the category equations and two inverse equations. -/
inductive Eqn : ∀ {a b}, C.Word a b → C.Word a b → Prop
  | same {a b} (p : C.Word a b) : Eqn p p
  | rev {a b} {p q : C.Word a b} : Eqn p q → Eqn q p
  | chain {a b} {p q r : C.Word a b} : Eqn p q → Eqn q r → Eqn p r
  | pair {a b c} {p q : C.Word a b} {r s : C.Word b c} :
    Eqn p q → Eqn r s → Eqn (.join p r) (.join q s)
  | assoc {a b c d} (p : C.Word a b) (q : C.Word b c) (r : C.Word c d) :
    Eqn (.join (.join p q) r) (.join p (.join q r))
  | left {a b} (p : C.Word a b) : Eqn (.join (.arrow (C.one a)) p) p
  | right {a b} (p : C.Word a b) : Eqn (.join p (.arrow (C.one b))) p
  | old {a b c} (f : C.Hom a b) (g : C.Hom b c) :
    Eqn (.join (.arrow f) (.arrow g)) (.arrow (C.mul f g))
  | unit {a b} (f : C.Hom a b) (w : C.weak f) :
    Eqn (.join (.arrow f) (.undo f w)) (.arrow (C.one a))
  | counit {a b} (f : C.Hom a b) (w : C.weak f) :
    Eqn (.join (.undo f w) (.arrow f)) (.arrow (C.one b))

/-- The word equivalence relation at fixed endpoints. -/
def equations (a b : C.Obj) : Setoid (C.Word a b) :=
  ⟨C.Eqn,⟨.same, .rev, .chain⟩⟩

/-- Ordinary localization with the same objects and equivalence classes of words. -/
def loc : Category where
  Obj := C.Obj
  Hom a b := Quotient (C.equations a b)
  one a := Quotient.mk _ (.arrow (C.one a))
  mul := Quotient.lift₂ (fun p q => Quotient.mk _ (.join p q))
    (fun _ _ _ _ h k => Quotient.sound (Eqn.pair h k))
  left f := Quotient.inductionOn f fun p => Quotient.sound (Eqn.left p)
  right f := Quotient.inductionOn f fun p => Quotient.sound (Eqn.right p)
  assoc f g h := Quotient.inductionOn₃ f g h fun p q r => Quotient.sound (Eqn.assoc p q r)

/-- The functor sending an arrow to its one-letter word. -/
def embed : Fun C.toCategory C.loc where
  obj x := x
  map f := Quotient.mk (C.equations _ _) (.arrow f)
  one _ := rfl
  mul f g := Quotient.sound (Eqn.rev (Eqn.old f g))

/-- The explicit inverse pair associated with a weak arrow. -/
def invert {x y} (f : C.Hom x y) (w : C.weak f) : Iso C.loc x y where
  to := C.embed.map f
  inv := Quotient.mk (C.equations _ _) (.undo f w)
  unit := Quotient.sound (Eqn.unit f w)
  counit := Quotient.sound (Eqn.counit f w)

variable {C} {D : Category.{w,z}} (F : Fun C.toCategory D)

/-- A choice of inverse to the image of each weak morphism. -/
structure Inverts where
  undo : ∀ {a b} (f : C.Hom a b), C.weak f → D.Hom (F.obj b) (F.obj a)
  unit : ∀ {a b} (f : C.Hom a b) (w : C.weak f), D.mul (F.map f) (undo f w) = D.one (F.obj a)
  counit : ∀ {a b} (f : C.Hom a b) (w : C.weak f), D.mul (undo f w) (F.map f) = D.one (F.obj b)

variable (H : Inverts (C := C) F) {a b : C.Obj}

/-- Evaluate a word by composing images and chosen inverses. -/
def eval : ∀ {a b}, C.Word a b → D.Hom (F.obj a) (F.obj b)
  | _, _, .arrow f => F.map f
  | _, _, .undo f w => H.undo f w
  | _, _, .join p q => D.mul (eval p) (eval q)

/-- Evaluation with chosen inverses respects the defining equations of localization. -/
theorem respects {p q : C.Word a b} (e : C.Eqn p q) : eval F H p = eval F H q := by
  induction e with
  | same => rfl
  | rev _ ih => exact ih.symm
  | chain _ _ ih jh => exact ih.trans jh
  | pair _ _ ih jh => simp only [eval, ih, jh]
  | assoc => exact D.assoc _ _ _
  | left => simp only [eval,F.one,D.left]
  | right => simp only [eval,F.one,D.right]
  | old f g => exact (F.mul f g).symm
  | unit f w => exact (H.unit f w).trans (F.one _).symm
  | counit f w => exact (H.counit f w).trans (F.one _).symm

/-- The resulting functor out of the category of word classes. -/
def lift : Fun C.loc D where
  obj a := F.obj a
  map := Quotient.lift (eval F H) (fun _ _ h => respects F H h)
  one := F.one
  mul f g := Quotient.inductionOn₂ f g fun _ _ => rfl

end Relative

namespace RelFun
variable {C : Relative.{u,v}} {D : Relative.{w,z}} (F : RelFun C D)

/-- Apply a relative functor and then localize in the target. -/
def downstairs : Fun C.toCategory D.loc where
  obj := F.obj
  map f := D.embed.map (F.map f)
  one x := by rw [F.one]; rfl
  mul f g := by exact (congrArg (fun h => D.embed.map h) (F.mul f g)).trans (D.embed.mul _ _)

/-- The target supplies inverses of all weak images. -/
def inverted : Relative.Inverts (C := C) F.downstairs where
  undo f w := (D.invert (F.map f) (F.weak f w)).inv
  unit f w := (D.invert (F.map f) (F.weak f w)).unit
  counit f w := (D.invert (F.map f) (F.weak f w)).counit

/-- Apply a relative functor to the letters of localized words. -/
def induced : Fun C.loc D.loc := Relative.lift F.downstairs F.inverted

end RelFun

/-- Bijections on all hom sets. -/
def FullyFaithful {C D : Category} (F : Fun C D) : Prop :=
  ∀ x y, Function.Injective (F.map (a := x) (b := y)) ∧
    Function.Surjective (F.map (a := x) (b := y))

/-- Every target object is isomorphic to an image object. -/
def EssentiallySurjective {C D : Category} (F : Fun C D) : Prop :=
  ∀ y, ∃ x, Nonempty (Iso D y (F.obj x))

/-- A fully faithful and essentially surjective functor. -/
def Equivalence {C D : Category} (F : Fun C D) : Prop :=
  FullyFaithful F ∧ EssentiallySurjective F

end WeakUnits.Ordinary
namespace WeakUnits.Ordinary
universe u v w z
variable {C : Relative.{u,v}} {D : Relative.{w,z}}

/-- The identity relative functor. -/
def RelFun.identity (C : Relative) : RelFun C C where
  obj := id
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ w := w

/-- Apply F first and G second. -/
def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  one x := by rw [F.one,G.one]
  mul f g := by rw [F.mul,G.mul]
  weak f h := G.weak _ (F.weak f h)

/-- One typed arrow, packaged so that finite lists can mix endpoints. -/
structure Edge (C : Relative) where
  a : C.Obj
  b : C.Obj
  arrow : C.Hom a b

/-- A diagram on the graph of the selected arrows. No square relations
are needed in its interior. -/
structure Diagram (C : Relative) (K : Edge C → Prop) where
  obj : C.Obj → C.Obj
  map : ∀ e, K e → C.Hom (obj e.a) (obj e.b)

/-- Retain all objects and only the arrow constraints in K. -/
def restrict (F : RelFun C C) (K : Edge C → Prop) : Diagram C K :=
  ⟨F.obj,fun e _ => F.map e.arrow⟩

variable {K : Edge C → Prop} {A B E : Diagram C K}

/-- Objectwise weak comparison commuting along every selected arrow. -/
structure Leg (A B : Diagram C K) where
  atObj : ∀ x, C.Hom (A.obj x) (B.obj x)
  we : ∀ x, C.weak (atObj x)
  square : ∀ e (h : K e),
    C.mul (A.map e h) (atObj e.b) = C.mul (atObj e.a) (B.map e h)

/-- Zigzags of comparisons. The length need not be uniform in K. -/
inductive Linked : Diagram C K → Diagram C K → Prop
  | step {A B : Diagram C K} : Leg A B → Linked A B
  | refl (A : Diagram C K) : Linked A A
  | rev {A B : Diagram C K} : Linked A B → Linked B A
  | join {A B E : Diagram C K} : Linked A B → Linked B E → Linked A E

/-- Comparisons local in the list of constrained edges. At vertices off
the list the only requirement is a point comparison. -/
def FiniteTest (F : RelFun C D) (Q : RelFun D C) : Prop :=
  ∀ l : List (Edge C), Linked (restrict (.identity C) (fun e => e ∈ l))
    (restrict (F.follow Q) (fun e => e ∈ l))

/-- On the complete side one natural zigzag works on all arrows. -/
def GlobalTest (F : RelFun C D) (Q : RelFun D C) : Prop :=
  Linked (restrict (.identity D) (fun _ => True)) (restrict (Q.follow F) (fun _ => True))

variable (F : RelFun C D) (Q : RelFun D C)
/-- Finite spans on the source and a global comparison on the target
suffice for an equivalence of ordinary localizations. -/
theorem ordinary_comparison (small : FiniteTest F Q) (big : GlobalTest F Q) :
    Equivalence F.induced := by sorry
/-- The global zigzag gives a natural isomorphism on all localized
words. The section is faithful and the realization is full between
objects in its image. -/
theorem ordinary_section (big : GlobalTest F Q) :
    (∃ p : ∀ a, Iso D.loc a (F.induced.obj (Q.induced.obj a)),
      ∀ {a b} (f : D.loc.Hom a b), D.loc.mul f (p b).to =
        D.loc.mul (p a).to (F.induced.map (Q.induced.map f))) ∧
    EssentiallySurjective F.induced ∧
    (∀ a b, Function.Injective (Q.induced.map (a := a) (b := b))) ∧
    ∀ a b, Function.Surjective (F.induced.map (a := Q.obj a) (b := Q.obj b)) := by sorry

/-- The ordinary comparison criterion applied twice. The two source
categories may have unrelated objects, morphisms and universes. -/
theorem ordinary_cospan {E : Relative} (G : RelFun E D) (R : RelFun D E)
    (left : FiniteTest F Q) (right : GlobalTest F Q)
    (left' : FiniteTest G R) (right' : GlobalTest G R) :
    ∃ k : Fun C.loc E.loc, Equivalence k := by sorry
end WeakUnits.Ordinary

namespace WeakUnits.Ordinary
universe u v
/-- Associativity is strict. No tensor unit is assumed. -/
structure Tensor (C : Category.{u,v}) where
  obj : C.Obj → C.Obj → C.Obj
  map : ∀ {a b c d}, C.Hom a b → C.Hom c d → C.Hom (obj a c) (obj b d)
  one : ∀ a b, map (C.one a) (C.one b) = C.one (obj a b)
  mul : ∀ {a b c d e f} (r : C.Hom a b) (s : C.Hom b c) (t : C.Hom d e) (v : C.Hom e f),
    map (C.mul r s) (C.mul t v) = C.mul (map r t) (map s v)
  assoc : ∀ a b c, obj (obj a b) c = obj a (obj b c)
  assoc_map : ∀ {a b c d e f} (p : C.Hom a b) (q : C.Hom c d) (r : C.Hom e f),
    HEq (map (map p q) r) (map p (map q r))

namespace Tensor
variable {C : Category.{u,v}}
/-- Tensoring on the right by e induces bijections of hom sets. -/
def Cancellable (T : Tensor C) (e : C.Obj) : Prop :=
  ∀ a b, Function.Injective (fun f : C.Hom a b => T.map f (C.one e)) ∧
    Function.Surjective (fun f : C.Hom a b => T.map f (C.one e))

/-- Index i denotes the word of length i+1. The arrows form the strict image
of the indiscrete category on these words, compatible with concatenation. -/
theorem word_selector (T : Tensor C) (e : C.Obj) (m : Iso C (T.obj e e) e)
    (k : T.Cancellable e) :
    ∃ (w : Nat → C.Obj) (f : ∀ i j, C.Hom (w i) (w j)),
      w 0 = e ∧ (∀ i j, w (i+j+1) = T.obj (w i) (w j)) ∧
      (∀ i, f i i = C.one (w i)) ∧
      (∀ i j k, C.mul (f i j) (f j k) = f i k) ∧
      ∀ i j r s, HEq (T.map (f i j) (f r s)) (f (i+r+1) (j+s+1)) := by sorry
end Tensor
end WeakUnits.Ordinary
