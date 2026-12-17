module
public import WeakUnits.ThetaAdjunction

@[expose] public section

/-!
# Left Kan extension of simplicial presheaves by collapse

The universal property of the ordinary left Kan extension is proved
directly from the adjunction. No colimit choice or fibrancy is required.
Consequently it preserves every objectwise property of arrows that can
be tested at the collapsed shapes, in particular monomorphisms.
-/
namespace WeakUnits.Theta
open WeakUnits.Pasting

variable {C D : Cat}

namespace Reduction
variable (H : Reduction C D)

def counit (y : D.Obj) := H.toLower (y := y) (C.unit (H.i.obj y))

theorem project_left (x : C.Obj) {y : D.Obj} (f : D.hom (H.r.obj x) y) :
    H.toLower (C.mul (H.projection x) (H.i.map f)) = f := by
  rw [H.target]
  unfold projection
  rw [H.lower, D.left]

theorem project_right {x y : C.Obj} (f : C.hom x y) :
    H.toLower (C.mul f (H.projection y)) = H.r.map f := by
  rw [H.source]
  unfold projection
  rw [H.lower, D.right]

theorem projection_natural {x y : C.Obj} (f : C.hom x y) :
    C.mul f (H.projection y) = C.mul (H.projection x) (H.i.map (H.r.map f)) := by
  have e := (H.project_right f).trans (H.project_left x (H.r.map f)).symm
  exact (H.higher _).symm.trans ((congrArg (fun a => H.toHigher a) e).trans (H.higher _))

theorem counit_natural {x y : D.Obj} (g : D.hom x y) :
    D.mul (H.r.map (H.i.map g)) (H.counit y) = D.mul (H.counit x) g := by
  unfold counit
  rw [← H.source, ← H.target, C.right, C.left]

theorem triangle_r (x : C.Obj) :
    D.mul (H.r.map (H.projection x)) (H.counit (H.r.obj x)) = D.unit (H.r.obj x) := by
  unfold counit
  rw [← H.source, C.right]
  exact H.lower _

theorem triangle_i (y : D.Obj) :
    C.mul (H.projection (H.i.obj y)) (H.i.map (H.counit y)) = C.unit (H.i.obj y) :=
  (H.higher _).symm.trans ((congrArg (fun a => H.toHigher a)
    (H.project_left _ (H.counit y))).trans (H.higher _))

end Reduction

/-- Simplicial presheaves on an arbitrary category of shapes. -/
structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t

def Pre.pull (F : Pre D) (r : Fun C D) : Pre C where
  obj x := F.obj (r.obj x)
  act f := F.act (r.map f)
  ident := by
    intro x n t
    rw [r.ident]
    exact F.ident t
  comp := by
    intro x y z n f g t
    rw [r.comp]
    exact F.comp _ _ _

structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n),
    (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)

theorem Transform.ext {F G : Pre C} {a b : Transform F G}
    (eq : ∀ x n (t : (F.obj x).obj n), (a.val x).app t = (b.val x).app t) : a = b := by
  have each (x : C.Obj) : a.val x = b.val x := by
    have e := funext fun n => funext (eq x n)
    change @(a.val x).app = @(b.val x).app at e
    generalize (a.val x) = u at e ⊢
    generalize (b.val x) = v at e ⊢
    cases u
    cases v
    dsimp at e
    subst_vars
    rfl
  cases a
  cases b
  dsimp at each
  cases funext each
  rfl

namespace Reduction
variable (H : Reduction C D) {F : Pre D} {X : Pre C}

def extend (a : Transform F (X.pull H.i)) : Transform (F.pull H.r) X where
  val x := (a.val (H.r.obj x)).thenMap (X.act (H.projection x))
  natural := by
    intro x y n f t
    change (X.act (H.projection x)).app ((a.val _).app ((F.act (H.r.map f)).app t)) =
      (X.act f).app ((X.act (H.projection y)).app ((a.val _).app t))
    erw [a.natural]
    exact (X.comp _ (H.i.map (H.r.map f)) _).trans
      ((congrArg (fun h => (X.act h).app ((a.val _).app t)) (H.projection_natural f).symm).trans
        (X.comp _ _ _).symm)

def restrict (b : Transform (F.pull H.r) X) : Transform F (X.pull H.i) where
  val y := (F.act (H.counit y)).thenMap (b.val (H.i.obj y))
  natural := by
    intro x y n f t
    have e := (F.comp (H.counit x) f t).trans
      ((congrArg (fun h => (F.act h).app t) (H.counit_natural f).symm).trans
        (F.comp _ _ _).symm)
    exact (congrArg (fun z => (b.val (H.i.obj x)).app z) e).trans (b.natural _ _)

theorem extend_restrict (b : Transform (F.pull H.r) X) : H.extend (H.restrict b) = b := by
  apply Transform.ext
  intro x n t
  have e := (F.comp (H.r.map (H.projection x)) (H.counit (H.r.obj x)) t).trans
    ((congrArg (fun h => (F.act h).app t) (H.triangle_r x)).trans (F.ident t))
  exact (b.natural (H.projection x) ((F.act (H.counit (H.r.obj x))).app t)).symm.trans
    (congrArg (fun z => (b.val x).app z) e)

theorem restrict_extend (a : Transform F (X.pull H.i)) : H.restrict (H.extend a) = a := by
  apply Transform.ext
  intro y n t
  have e := (X.comp (H.projection (H.i.obj y)) (H.i.map (H.counit y)) ((a.val y).app t)).trans
    ((congrArg (fun h => (X.act h).app ((a.val y).app t)) (H.triangle_i y)).trans
      (X.ident _))
  exact (congrArg (fun z => (X.act (H.projection (H.i.obj y))).app z)
    (a.natural (H.counit y) t)).trans e

theorem left_kan (a : Transform F (X.pull H.i)) :
    ∃ b : Transform (F.pull H.r) X, H.restrict b = a ∧
      ∀ c, H.restrict c = a → c = b := by
  refine ⟨H.extend a,H.restrict_extend a,?_⟩
  intro c e
  exact (H.extend_restrict c).symm.trans (congrArg H.extend e)

def push {G : Pre D} (a : Transform F G) : Transform (F.pull H.r) (G.pull H.r) :=
  ⟨fun x => a.val (H.r.obj x),fun f t => a.natural (H.r.map f) t⟩

theorem pointwise {G : Pre D} (a : Transform F G)
    (P : ∀ {K L : Simp}, Map K L → Prop) (pa : ∀ y, P (a.val y)) :
    ∀ x, P ((H.push a).val x) := fun x => pa (H.r.obj x)

theorem mono {G : Pre D} (a : Transform F G)
    (ha : ∀ y n, Function.Injective (@Map.app _ _ (a.val y) n)) :
    ∀ x n, Function.Injective (@Map.app _ _ ((H.push a).val x) n) :=
  fun x => ha (H.r.obj x)

end Reduction

def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) :
    Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)

/-- Extension against all objectwise monomorphisms satisfying an
additional test P, such as objectwise weak equivalence. -/
def InjectiveFor (P : ∀ {K L : Simp}, Map K L → Prop) (X : Pre C) : Prop :=
  ∀ {F G : Pre C} (a : Transform F G),
    (∀ y n, Function.Injective (@Map.app _ _ (a.val y) n)) →
    (∀ y, P (a.val y)) → ∀ b : Transform F X, ∃ c : Transform G X, a.thenMap c = b

/-- Restriction through the inclusion preserves the injective lifting
property. This applies to each successive truncation. -/
theorem Reduction.restrict_injective (H : Reduction C D) {P : ∀ {K L : Simp}, Map K L → Prop}
    {X : Pre C} (fib : InjectiveFor P X) : InjectiveFor P (X.pull H.i) := by
  intro F G a mono test b
  obtain ⟨c,e⟩ := fib (H.push a) (H.mono a mono) (H.pointwise a P test) (H.extend b)
  refine ⟨H.restrict c,?_⟩
  have eq : H.extend (a.thenMap (H.restrict c)) = H.extend b := by
    change (H.push a).thenMap (H.extend (H.restrict c)) = H.extend b
    rw [H.extend_restrict]
    exact e
  exact (H.restrict_extend _).symm.trans
    ((congrArg H.restrict eq).trans (H.restrict_extend b))

end WeakUnits.Theta
