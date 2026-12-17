module
public import Std

@[expose] public section

/-!
# Ordinary localization by words

This is the categorical construction used in our comparison result for
the ordinary localizations in §§13 and 15. Formal backwards arrows are
allowed precisely for the marked morphisms. The congruence includes the
relations of the original category and both inverse equations.
We use diagrammatic order for composition throughout.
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

structure Iso (C : Category) (x y : C.Obj) where
  to : C.Hom x y
  inv : C.Hom y x
  unit : C.mul to inv = C.one x
  counit : C.mul inv to = C.one y

namespace Iso
variable {C D : Category} {a b c d : C.Obj}

def refl (x : C.Obj) : Iso C x x := ⟨C.one x,C.one x,C.left _,C.right _⟩

def symm (p : Iso C a b) : Iso C b a := ⟨p.inv,p.to,p.counit,p.unit⟩

def trans (p : Iso C a b) (q : Iso C b c) : Iso C a c where
  to := C.mul p.to q.to
  inv := C.mul q.inv p.inv
  unit := by rw [C.assoc, ← C.assoc q.to, q.unit, C.left, p.unit]
  counit := by rw [C.assoc, ← C.assoc p.inv, p.counit, C.left, q.counit]

def map (F : Fun C D) (p : Iso C a b) : Iso D (F.obj a) (F.obj b) where
  to := F.map p.to
  inv := F.map p.inv
  unit := by rw [← F.mul,p.unit,F.one]
  counit := by rw [← F.mul,p.counit,F.one]

theorem cancel (p : Iso C b c) {f g : C.Hom a b} (e : C.mul f p.to = C.mul g p.to) :
    f = g := by
  have h := congrArg (fun t => C.mul t p.inv) e
  simpa only [C.assoc, p.unit, C.right] using h

theorem flip (p : Iso C a b) (q : Iso C c d) {f : C.Hom a c} {g : C.Hom b d}
    (h : C.mul f q.to = C.mul p.to g) : C.mul g q.inv = C.mul p.inv f := by
  apply q.cancel
  rw [C.assoc,q.counit,C.right,C.assoc,h,← C.assoc,p.counit,C.left]

theorem back (p : Iso C a b) (q : Iso C c d) (f : Iso C a c) (g : Iso C b d)
    (h : C.mul f.to q.to = C.mul p.to g.to) :
    C.mul f.inv p.to = C.mul q.to g.inv := by
  apply g.cancel
  rw [C.assoc, ← h, ← C.assoc f.inv, f.counit, C.left,
    C.assoc, g.counit, C.right]

end Iso

/-- A category with marked arrows. Saturation is unnecessary here. -/
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop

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

def equations (a b : C.Obj) : Setoid (C.Word a b) :=
  ⟨C.Eqn,⟨.same, .rev, .chain⟩⟩

def loc : Category where
  Obj := C.Obj
  Hom a b := Quotient (C.equations a b)
  one a := Quotient.mk _ (.arrow (C.one a))
  mul := Quotient.lift₂ (fun p q => Quotient.mk _ (.join p q))
    (fun _ _ _ _ h k => Quotient.sound (Eqn.pair h k))
  left f := Quotient.inductionOn f fun p => Quotient.sound (Eqn.left p)
  right f := Quotient.inductionOn f fun p => Quotient.sound (Eqn.right p)
  assoc f g h := Quotient.inductionOn₃ f g h fun p q r => Quotient.sound (Eqn.assoc p q r)

def embed : Fun C.toCategory C.loc where
  obj x := x
  map f := Quotient.mk (C.equations _ _) (.arrow f)
  one _ := rfl
  mul f g := Quotient.sound (Eqn.rev (Eqn.old f g))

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

def eval : ∀ {a b}, C.Word a b → D.Hom (F.obj a) (F.obj b)
  | _, _, .arrow f => F.map f
  | _, _, .undo f w => H.undo f w
  | _, _, .join p q => D.mul (eval p) (eval q)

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

def lift : Fun C.loc D where
  obj a := F.obj a
  map := Quotient.lift (eval F H) (fun _ _ h => respects F H h)
  one := F.one
  mul f g := Quotient.inductionOn₂ f g fun _ _ => rfl


/-- Factorization through localization is unique on all arrows once the
object map is fixed. No equality of the chosen inverses is assumed. -/
theorem lift_unique
    (g : ∀ {x y : C.Obj}, C.loc.Hom x y → D.Hom (F.obj x) (F.obj y))
    (orig : ∀ {x y : C.Obj} (f : C.Hom x y), g (C.embed.map f) = F.map f)
    (mul : ∀ {x y z : C.Obj} (f : C.loc.Hom x y) (h : C.loc.Hom y z),
      g (C.loc.mul f h) = D.mul (g f) (g h))
    (t : C.loc.Hom a b) : g t = (lift F H).map t := by
  induction t using Quotient.inductionOn with | _ p =>
  induction p with
  | arrow f => exact orig f
  | @undo x y f w =>
    let h : Iso D (F.obj x) (F.obj y) := ⟨F.map f,H.undo f w,H.unit f w,H.counit f w⟩
    apply h.cancel
    change D.mul (g (C.invert f w).inv) (F.map f) = D.mul (H.undo f w) (F.map f)
    rw [H.counit, ← orig f]
    refine (mul (C.invert f w).inv (C.embed.map f)).symm.trans ?_
    have e : C.loc.mul (C.invert f w).inv (C.embed.map f) = C.embed.map (C.one y) :=
      (C.invert f w).counit
    exact (congrArg (fun (k : C.loc.Hom y y) => g k) e).trans ((orig _).trans (F.one _))
  | join p q ih jh =>
    let x := Quotient.mk (C.equations _ _) p
    let y := Quotient.mk (C.equations _ _) q
    exact (mul x y).trans ((congr (congrArg (@D.mul _ _ _) ih) jh).trans
      ((lift F H).mul x y).symm)

end Relative

namespace RelFun
variable {C : Relative.{u,v}} {D : Relative.{w,z}} (F : RelFun C D)

def downstairs : Fun C.toCategory D.loc where
  obj := F.obj
  map f := D.embed.map (F.map f)
  one x := by rw [F.one]; rfl
  mul f g := by exact (congrArg (fun h => D.embed.map h) (F.mul f g)).trans (D.embed.mul _ _)

def inverted : Relative.Inverts (C := C) F.downstairs where
  undo f w := (D.invert (F.map f) (F.weak f w)).inv
  unit f w := (D.invert (F.map f) (F.weak f w)).unit
  counit f w := (D.invert (F.map f) (F.weak f w)).counit

def induced : Fun C.loc D.loc := Relative.lift F.downstairs F.inverted

theorem map_embed {x y} (f : C.Hom x y) :
    F.induced.map (C.embed.map f) = D.embed.map (F.map f) := rfl

theorem map_undo {x y} (f : C.Hom x y) (w : C.weak f) :
    F.induced.map (C.invert f w).inv = (D.invert (F.map f) (F.weak f w)).inv := rfl

end RelFun

def FullyFaithful {C D : Category} (F : Fun C D) : Prop :=
  ∀ x y, Function.Injective (F.map (a := x) (b := y)) ∧
    Function.Surjective (F.map (a := x) (b := y))

def EssentiallySurjective {C D : Category} (F : Fun C D) : Prop :=
  ∀ y, ∃ x, Nonempty (Iso D y (F.obj x))

def Equivalence {C D : Category} (F : Fun C D) : Prop :=
  FullyFaithful F ∧ EssentiallySurjective F

end WeakUnits.Ordinary
