module
public import WeakUnits.Theta

@[expose] public section

/-!
# Horizontal pasting on a wreath category

For a free path category every label on a wreath shape uses just the
horizontal string of composable paths. Higher cells go to identities.
We model its nerve by pullback along the outer projection. In particular
the representable at a horizontal shape corresponds to a simplex by
the reflection theorem. A horizontal spine is its subobject of maps
traversing at most one position.

We transfer extension problems on arbitrary wreath shapes to Δ and back.
Only lifts for horizontal Segal cores and for deformation retracts with
pulled-back horizontal monos are required of the target. In particular
no extension property on the nerve of the graph is assumed.
-/

namespace WeakUnits.Theta
open WeakUnits.Pasting

variable {C : Cat} {X Y W : Simp} {A B : Sub X} {U V : Sub Y} {D : Sub W}

/-- A simplicial presheaf on the wreath product. -/
structure Space (C : Cat) where
  obj : Shape C → Simp
  act : ∀ {x y}, Hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (unit x)).app t = t
  comp : ∀ {x y z n} (f : Hom x y) (g : Hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (mul f g)).app t

def Space.restrict (T : Space C) : Diagram where
  obj m := T.obj (horizontal C m)
  act f := T.act (includeArrow C f)
  ident := by
    intro m n x
    have e : includeArrow C (Arrow.ident m) = unit (horizontal C m) := horizontal_ext rfl
    rw [e]
    exact T.ident _
  comp := by
    intro k m n l f g x
    have e : mul (includeArrow C f) (includeArrow C g) = includeArrow C (f.comp g) :=
      horizontal_ext rfl
    exact (T.comp _ _ x).trans (congrArg (fun h => (T.act h).app x) e)

/-- Maps into T from the outer pullback of A, parametrized by the
vertical subobject V. Naturality holds for all decorated wreath arrows. -/
structure Family (T : Space C) (A : Sub X) (V : Sub Y) where
  val : ∀ S (x : X.obj S.len), A.has x → PartialMap V (T.obj S)
  natural : ∀ {S R : Shape C} (f : Hom S R) (x : X.obj R.len) (hx : A.has x),
    val S (X.act f.outer x) (A.stable f.outer hx) = (val R x hx).post (T.act f)

namespace Family
variable {T : Space C}

theorem ext {a b : Family T A V} (h : ∀ S x hx, a.val S x hx = b.val S x hx) : a = b := by
  cases a
  cases b
  dsimp at h
  cases funext fun S => funext fun x => funext (h S x)
  rfl

/-- Restrict to horizontal shapes. -/
def down (a : Family T A V) : PartialMap A (T.restrict.power V) where
  val x hx := a.val (horizontal C _) x hx
  natural f x hx := a.natural (includeArrow C f) x hx

/-- Extend uniquely by applying the collapse map of the shape. -/
def up (a : PartialMap A (T.restrict.power V)) : Family T A V where
  val S x hx := PartialMap.post (a.val x hx) (T.act (collapse S))
  natural := by
    intro S R f x hx
    have e : (a.val (X.act f.outer x) (A.stable f.outer hx)) =
        PartialMap.post (a.val x hx) (T.act (includeArrow C f.outer)) :=
      a.natural _ _ _
    rw [e]
    apply PartialMap.ext
    intro m y hy
    let t := PartialMap.val (a.val x hx) y hy
    exact (T.comp (collapse S) (includeArrow C f.outer) t).trans
      ((congrArg (fun g => (T.act g).app t) (collapse_natural f).symm).trans
        (T.comp f (collapse R) t).symm)

theorem down_up (a : PartialMap A (T.restrict.power V)) : (up (T := T) a).down = a := by
  apply PartialMap.ext
  intro m x hx
  have eq : collapse (horizontal C m) = unit (horizontal C m) := horizontal_ext rfl
  apply PartialMap.ext
  intro n y hy
  let t := PartialMap.val (a.val x hx) y hy
  exact (congrArg (fun g => (T.act g).app t) eq).trans (T.ident t)

theorem up_down (a : Family T A V) : up a.down = a := by
  apply ext
  intro S x hx
  have natural := a.natural (collapse S) x hx
  have eq (y : X.obj S.len) (hy : A.has y) (e : y = x) :
      a.val S y hy = a.val S x hx := by subst y; rfl
  exact natural.symm.trans (eq _ (A.stable _ hx) (X.ident x))

theorem injective : Function.Injective (@down C X Y A V T) := by
  intro a b e
  exact (up_down a).symm.trans ((congrArg up e).trans (up_down b))

def rest (a : Family T B V) (h : Below A B) : Family T A V where
  val S x hx := a.val S x (h x hx)
  natural f x hx := a.natural f x (h x hx)

def pre (a : Family T A D) (i : Map Y W)
    (j : ∀ {n} (y : Y.obj n), V.has y → D.has (i.app y)) : Family T A V where
  val S x hx := (a.val S x hx).pull i j
  natural f x hx :=
    congrArg (fun t => PartialMap.pull t i j) (a.natural f x hx)

end Family

/-- Lifting on the wreath site for horizontal subobjects and vertical maps. -/
def Extend (T : Space C) (h : Below A B) (i : Map Y W)
    (j : ∀ {n} (y : Y.obj n), V.has y → D.has (i.app y)) : Prop :=
  ∀ (a : Family T A D) (b : Family T B V), a.pre i j = b.rest h →
    ∃ s : Family T B D, s.rest h = a ∧ s.pre i j = b

def vert (T : Space C) (i : Map Y W)
    (j : ∀ {n} (y : Y.obj n), V.has y → D.has (i.app y)) :
    Map (T.restrict.power D) (T.restrict.power V) where
  app z := PartialMap.pull z i j
  natural _ _ := rfl

/-- The correspondence of mapping problems is exact in both directions. -/
theorem transfer (T : Space C) (h : Below A B) (i : Map Y W)
    (j : ∀ {n} (y : Y.obj n), V.has y → D.has (i.app y)) :
    Extend (V := V) (D := D) T h i j ↔ Lifts (vert T i j) h := by
  constructor
  · intro ext a b e
    have glue : (Family.up (T := T) a).pre i j = (Family.up (T := T) b).rest h := by
      apply Family.injective
      change ((Family.up (T := T) a).down.post (vert T i j)) =
        (Family.up (T := T) b).down.restr h
      rw [Family.down_up, Family.down_up]
      exact e
    obtain ⟨s,f,g⟩ := ext _ _ glue
    exact ⟨s.down,(congrArg Family.down f).trans (Family.down_up _),
      (congrArg Family.down g).trans (Family.down_up _)⟩
  · intro ext a b e
    obtain ⟨s,f,g⟩ := ext a.down b.down (congrArg Family.down e)
    refine ⟨Family.up s,Family.injective ?_,Family.injective ?_⟩
    · exact (congrArg (fun z => PartialMap.restr z h) (Family.down_up s)).trans f
    · exact (congrArg (fun z => PartialMap.post z (vert T i j)) (Family.down_up s)).trans g

def identity (Y : Simp) : Map Y Y := ⟨fun z => z,fun _ _ => rfl⟩

/-- Vertical subobject test with full horizontal target. -/
def Exact (T : Space C) (A : Sub X) : Prop :=
  ∀ {Y : Simp} {U V : Sub Y} (u : Below U V),
    Extend (V := U) (D := V) (A := A) (B := full X) T (fun _ _ => trivial) (identity Y) u

/-- The part of injective fibrancy needed on the wreath site. -/
def Fibrant (T : Space C) : Prop :=
  ∀ {Y W : Simp} {V : Sub Y} {D : Sub W} {i : Map Y W} (R : Retract V D i),
    ∀ {X : Simp} {A B : Sub X} (h : Below A B), Extend (V := V) (D := D) T h i R.into

/-- The Segal-core tests at all horizontal shapes. -/
def HorizontalSegal (T : Space C) := ∀ n, Exact T (spine n)

theorem restrict_fibrant {T : Space C} (fib : Fibrant T) : LiftsRetracts T.restrict :=
  fun {_ _ _ _ _} R {_ _ _} h => (transfer _ _ _ _).mp (fib R h)

theorem restrict_local {T : Space C} (loc : HorizontalSegal T) : Local T.restrict :=
  fun u n => (transfer _ _ _ _).mp (loc n u)

/-- A map into the horizontal n-string lies in its core if and only
if it factors through a consecutive interval of length zero or one. -/
theorem spine_iff {S : Shape C} {n} (f : Hom S (horizontal C n)) :
    (spine n).has f.outer ↔
      ∃ (k : Nat) (_ : k ≤ 1) (a : Nat) (h : a + k ≤ n)
        (g : Hom S (horizontal C k)),
        mul g (includeArrow C (Arrow.shift a h)) = f := by
  constructor
  · intro e
    refine ⟨f.outer.span,e,f.outer.first,
      Nat.le_trans (Nat.le_of_eq f.outer.endpoint) f.outer.last_le,
      lift _ f.outer.norm, horizontal_ext f.outer.factor⟩
  · rintro ⟨k,hk,a,h,g,rfl⟩
    exact Nat.le_trans (Nat.le_of_eq (Arrow.span_shift (k := k) g.outer a h))
      (Nat.le_trans (Arrow.span_le g.outer) hk)

/-- Comparison for the horizontal path-category nerve on the entire
wreath product. The source consists of the object set with a 1-globe
attached for each generating edge, as proved by Graph.attach_generators.
For each vertical inclusion, a coherent family over the generators and a
compatible family over the smaller parameter extend simultaneously. -/
theorem horizontal_pasting (T : Space C) (fib : Fibrant T) (loc : HorizontalSegal T)
    (G : Graph) : Exact T G.generators := by
  intro Y U V u
  exact (transfer _ _ _ _).mpr
    (G.pasting_mapping T.restrict (restrict_fibrant fib) (restrict_local loc) u)

/-- The j = 1 case of the comparison tested on Θ₄. -/
theorem pasting_one (T : Space (theta 3)) (fib : Fibrant T) (loc : HorizontalSegal T)
    (G : Graph) : Exact T G.generators :=
  horizontal_pasting T fib loc G

end WeakUnits.Theta
