module
public import WeakUnits.PastingLifting

@[expose] public section

/-!
# Mapping spaces into simplicial spaces

The first index of a diagram is horizontal, the second vertical. We test
the map of vertical mapping spaces by all vertical subobject inclusions
U ⊆ V. This gives a family of horizontal lifting problems. To carry out
cancellation we use V × Δ[1] with each interval over U collapsed separately.

The target assumptions are spine lifting against all vertical inclusions
and initial-point lifting for these relative cylinders against all horizontal
inclusions. The latter is the part of injective fibrancy used below. It
does not mention spines, free categories, or their nerves.
-/

namespace WeakUnits.Pasting
variable {X Y : Simp} {U V : Sub Y} {A B : Sub X} {m n : Nat}

/-- A simplicial object in simplicial sets. -/
structure Diagram where
  obj : Nat → Simp
  act : ∀ {k m}, Arrow k m → Map (obj m) (obj k)
  ident : ∀ {m n} (x : (obj m).obj n), (act (Arrow.ident m)).app x = x
  comp : ∀ {k m n l} (f : Arrow k m) (g : Arrow m n) (x : (obj n).obj l),
    (act f).app ((act g).app x) = (act (f.comp g)).app x

/-- At each horizontal level, take the simplicial maps of V into that
vertical simplicial set. -/
def Diagram.power (T : Diagram) (V : Sub Y) : Simp where
  obj m := PartialMap V (T.obj m)
  act f x := x.post (T.act f)
  ident _ := PartialMap.ext fun _ _ => T.ident _
  comp f g _ := PartialMap.ext fun _ _ => T.comp f g _

def Diagram.test (T : Diagram) (u : Below U V) : Map (T.power V) (T.power U) where
  app x := PartialMap.restr x u
  natural _ _ := rfl

namespace Cylinder

/-- Collapse precisely the intervals over the prescribed subobject. -/
inductive Fold (U : Sub Y) (n : Nat) :
    (Y.obj n × Arrow n 1) → (Y.obj n × Arrow n 1) → Prop where
  | atBase (x : Y.obj n) (h : U.has x) (s t : Arrow n 1) : Fold U n (x,s) (x,t)

abbrev Piece (U : Sub Y) (n : Nat) := Quot (Fold U n)

def move (f : Arrow m n) : Piece U n → Piece U m :=
  Quot.lift (fun v => Quot.mk _ (Y.act f v.1, f.comp v.2)) (by
    intro x y e
    cases e with
    | atBase _ h _ _ => exact Quot.sound (.atBase _ (U.stable f h) _ _))

def cyl (U : Sub Y) : Simp where
  obj := Piece U
  act := move
  ident z := by
    refine Quot.inductionOn z ?_
    rintro ⟨x,t⟩
    exact congrArg (fun w => Quot.mk (Fold U _) (w,t)) (Y.ident x)
  comp f g z := by
    refine Quot.inductionOn z ?_
    rintro ⟨x,t⟩
    exact congrArg (fun w => Quot.mk (Fold U _) (w,(f.comp g).comp t)) (Y.comp f g x)

def pr {n} : Piece U n → Y.obj n :=
  Quot.lift Prod.fst (by intro x y e; cases e; rfl)

theorem pr_move (f : Arrow m n) (z : Piece U n) :
    pr (move f z) = Y.act f (pr z) := by
  refine Quot.inductionOn z ?_
  intros
  rfl

def const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _

def atTime (U : Sub Y) (i : Fin 2) (x : Y.obj n) : Piece U n :=
  Quot.mk _ (x,const i n)

theorem collapsed (x : Y.obj n) (h : U.has x) :
    atTime U 0 x = atTime U 1 x := Quot.sound (.atBase _ h _ _)

theorem only_base (x : Y.obj n) (e : atTime U 0 x = atTime U 1 x) :
    U.has x := by
  let tag : Piece U n → Prop := Quot.lift (fun z => U.has z.1 ∨ z.2.first = 0) (by
    intro v w he
    cases he with
    | atBase _ h _ _ => exact propext ⟨fun _ => .inl h,fun _ => .inl h⟩)
  have ok : tag (atTime U 0 x) := Or.inr rfl
  rw [e] at ok
  exact ok.resolve_right (by change ¬ (1 : Nat) = 0; decide)

/-- The relative cylinder on V. -/
def body (U V : Sub Y) : Sub (cyl U) where
  has z := V.has (pr (U := U) z)
  stable f z h := (pr_move f (U := U) z).symm ▸ V.stable f h

/-- The union of the two endpoint copies of V. -/
def ends (U V : Sub Y) : Sub (cyl U) where
  has z := ∃ x, V.has x ∧ (atTime U 0 x = z ∨ atTime U 1 x = z)
  stable := by
    rintro k m b _ ⟨x,h,rfl|rfl⟩
    · exact ⟨Y.act b x, V.stable b h, Or.inl rfl⟩
    · exact ⟨Y.act b x, V.stable b h, Or.inr rfl⟩

theorem incl (U V : Sub Y) : Below (ends U V) (body U V) := by
  rintro n z ⟨x,h,rfl|rfl⟩ <;> exact h

theorem onEnd (U : Sub Y) (i : Fin 2) {x : Y.obj n} (h : V.has x) :
    (ends U V).has (atTime U i x) := by
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · exact ⟨x,h,Or.inl rfl⟩
  · exact ⟨x,h,Or.inr rfl⟩

/-- Evaluation at an endpoint. -/
def evaluate (T : Diagram) (U V : Sub Y) (i : Fin 2) :
    Map (T.power (ends U V)) (T.power V) where
  app z := {
    val _ h := PartialMap.val z _ (onEnd U i h)
    natural f _ h := PartialMap.natural z f _ (onEnd U i h) }
  natural _ _ := rfl

def reflMap (T : Diagram) (U V : Sub Y) : Map (T.power V) (T.power (body U V)) where
  app z := {
    val x hx := PartialMap.val z (pr (U := U) x) hx
    natural := by
      intro k m f x hx
      revert hx
      induction x using Quot.inductionOn
      rename_i q
      intro h
      exact PartialMap.natural z f q.1 h }
  natural _ _ := rfl


section Gluing
variable {Z : Simp} (u : Below U V) (a b : PartialMap V Z)
  (agree : a.restr u = b.restr u)

open Classical in
noncomputable def glue {n} (z : Piece U n) (h : (ends U V).has z) : Z.obj n :=
  if atTime U 0 (pr z) = z then a.val (pr z) (incl U V _ h)
  else b.val (pr z) (incl U V _ h)

theorem zero (x : Y.obj n) (h : V.has x) :
    glue a b (atTime U 0 x) (onEnd U 0 h) = a.val x h :=
  ite_eq_left rfl

include agree in
theorem one (x : Y.obj n) (h : V.has x) :
    glue a b (atTime U 1 x) (onEnd U 1 h) = b.val x h := by
  unfold glue
  split
  · next hx => exact val_eq agree x (only_base x hx)
  · rfl

noncomputable def pair : PartialMap (ends U V) Z where
  val z h := glue a b z h
  natural := by
    rintro k m f _ ⟨x,h,hx|hx⟩ <;> subst_vars
    · exact (zero a b _ (V.stable f h)).trans
        ((a.natural f x h).trans (congrArg (Z.act f) (zero a b x h).symm))
    · exact (one u a b agree _ (V.stable f h)).trans
        ((b.natural f x h).trans (congrArg (Z.act f) (one u a b agree x h).symm))

end Gluing
/-- A relative cylinder lifting condition. Only the inclusion of one
copy of V in the relative cylinder is tested against horizontal monos. -/
def Fibrant (T : Diagram) : Prop :=
  ∀ {Y : Simp} {U V : Sub Y}, Below U V →
  ∀ {X : Simp} {A B : Sub X} (h : Below A B),
    Lifts ((T.test (incl U V)).thenMap (evaluate T U V 0)) h

noncomputable def paths (T : Diagram) (fib : Fibrant T) (u : Below U V) :
    PathObject (T.test u) (T.test (incl U V)) where
  fst := evaluate T U V 0
  snd := evaluate T U V 1
  over := by
    intro m z
    apply PartialMap.ext
    intro n x h
    have aux (y w : Piece U n) (e : y = w) (hy : (body U V).has y)
        (hw : (body U V).has w) : PartialMap.val z y hy = PartialMap.val z w hw := by
      subst w
      rfl
    exact aux _ _ (collapsed x h) (u x h) (u x h)
  pair a b e := pair u a b e
  left a b _ := PartialMap.ext fun x h => zero a b x h
  right a b e := PartialMap.ext fun x h => one u a b e x h
  natural := by
    intro k m f a b e e'
    apply PartialMap.ext
    rintro n _ ⟨x,h,hx|hx⟩ <;> subst_vars
    · exact (zero (PartialMap.post a (T.act f)) (PartialMap.post b (T.act f)) x h).trans
        (congrArg (fun t => (T.act f).app t) (zero a b x h).symm)
    · exact (one u (PartialMap.post a (T.act f)) (PartialMap.post b (T.act f)) e' x h).trans
        (congrArg (fun t => (T.act f).app t) (one u a b e x h).symm)
  refl := reflMap T U V
  diagonal := by
    intro m a
    apply PartialMap.ext
    rintro n _ ⟨x,h,hx|hx⟩ <;> subst_vars
    · exact (zero a a x h).symm
    · exact (one u a a rfl x h).symm
  extend := fun h => fib u h

end Cylinder

/-- A restriction of cotensors associated to an actual vertical inclusion. -/
inductive Vertical (T : Diagram) : {K L : Simp} → Map K L → Prop where
  | test {Y : Simp} {U V : Sub Y} (u : Below U V) : Vertical T (T.test u)

/-- The spine maps into T lift against all vertical subobject inclusions. -/
def Local (T : Diagram) : Prop :=
  ∀ {Y : Simp} {U V : Sub Y} (u : Below U V) (n : Nat),
    Lifts (A := spine n) (B := full (simplex n)) (T.test u) (fun _ _ => trivial)

def verticalTests (T : Diagram) (fib : Cylinder.Fibrant T) (loc : Local T) : Tests where
  selected := Vertical T
  spineLift := by
    intro K L p hp n
    cases hp with
    | test u => exact loc u n
  path := by
    intro K L p hp
    cases hp with
    | @test Y U V u =>
      exact ⟨_,_,_,.test (Cylinder.incl U V),⟨Cylinder.paths T fib u⟩⟩

/-- Restriction from the full nerve to the generators has the lifting
property for *all* vertical subobject inclusions. The target assumptions
are independent of the graph. -/
theorem Graph.segal_lifts (G : Graph) (T : Diagram) (fib : Cylinder.Fibrant T)
    (loc : Local T) (u : Below U V) :
    Lifts (A := G.generators) (B := full G.nerve) (T.test u) (fun _ _ => trivial) :=
  G.pasting_lifts (verticalTests T fib loc) (Vertical.test u)


/-- A strong deformation retraction of simplicial sets restricting to
the given subobjects. The homotopy is parameterized by the whole
simplicial interval and fixes the injection at every time. -/
structure Retract {W Y : Simp} (V : Sub Y) (B : Sub W) (i : Map Y W) where
  into : ∀ {n} (y : Y.obj n), V.has y → B.has (i.app y)
  back : Map W Y
  land : ∀ {n} (x : W.obj n), B.has x → V.has (back.app x)
  ret : ∀ {n} (y : Y.obj n), back.app (i.app y) = y
  deform : ∀ {n}, W.obj n → Arrow n 1 → W.obj n
  stay : ∀ {n} (x : W.obj n) (t : Arrow n 1), B.has x → B.has (deform x t)
  natural : ∀ {k n} (f : Arrow k n) (x : W.obj n) t,
    deform (W.act f x) (f.comp t) = W.act f (deform x t)
  start : ∀ {n} (x : W.obj n), deform x (Cylinder.const 0 n) = i.app (back.app x)
  finish : ∀ {n} (x : W.obj n), deform x (Cylinder.const 1 n) = x
  fixed : ∀ {n} (y : Y.obj n) (t : Arrow n 1), deform (i.app y) t = i.app y

def Diagram.along (T : Diagram) {W : Simp} {B : Sub W} {i : Map Y W} (R : Retract V B i) :
    Map (T.power B) (T.power V) where
  app z := PartialMap.pull z i R.into
  natural _ _ := rfl

/-- The lifting property of an injectively fibrant diagram used in
dimension one. A horizontal mono and a vertical strong deformation
retract specify the two factors of the lifting problem. -/
def LiftsRetracts (T : Diagram) : Prop :=
  ∀ {Y W : Simp} {V : Sub Y} {B : Sub W} {i : Map Y W} (R : Retract V B i),
    ∀ {X : Simp} {A C : Sub X} (h : Below A C), Lifts (T.along R) h

namespace Cylinder

def meet (t u : Arrow n 1) : Arrow n 1 where
  atV i h := min (t.atV i h) (u.atV i h)
  bound i h := Nat.le_trans (Nat.min_le_left _ _) (t.bound i h)
  mono i j hi hj le := by
    have := t.mono i j hi hj le
    have := u.mono i j hi hj le
    omega

theorem meet_zero (t : Arrow n 1) : meet t (const 0 n) = const 0 n :=
  Arrow.ext fun i h => Nat.min_eq_right (Nat.zero_le (t.atV i h))

theorem meet_one (t : Arrow n 1) : meet t (const 1 n) = t :=
  Arrow.ext fun i h => Nat.min_eq_left (t.bound i h)

theorem zero_meet (t : Arrow n 1) : meet (const 0 n) t = const 0 n :=
  Arrow.ext fun i h => Nat.min_eq_left (Nat.zero_le (t.atV i h))

def slide (z : Piece U n) (t : Arrow n 1) : Piece U n :=
  Quot.lift (fun p => Quot.mk _ (p.1,meet p.2 t)) (by
    intro x y h
    cases h with
    | atBase _ e _ _ => exact Quot.sound (.atBase _ e _ _)) z

def foot (U : Sub Y) : Map Y (cyl U) where
  app x := atTime U 0 x
  natural _ _ := rfl

/-- The quotient is still a simplicial cylinder contracting onto its
initial end, via the minimum on the ordered interval. -/
def retract (U V : Sub Y) : Retract V (body U V) (foot U) where
  into _ h := h
  back := ⟨pr,pr_move⟩
  land _ h := h
  ret _ := rfl
  deform z t := slide (U := U) z t
  stay := by
    intro n x t hx
    revert hx
    induction x using Quot.inductionOn
    exact fun h => h
  natural := by
    intro k n f x t
    induction x using Quot.inductionOn
    rfl
  start := by
    intro n x
    induction x using Quot.inductionOn
    rename_i q
    exact congrArg (fun s => Quot.mk (Fold U _) (q.1,s)) (meet_zero q.2)
  finish := by
    intro n x
    induction x using Quot.inductionOn
    rename_i q
    exact congrArg (fun s => Quot.mk (Fold U _) (q.1,s)) (meet_one q.2)
  fixed y t := congrArg (fun s => Quot.mk (Fold U _) (y,s)) (zero_meet t)

theorem of_retracts {T : Diagram} (f : LiftsRetracts T) : Fibrant T :=
  fun {_ U V} _ {_ _ _} h => f (retract U V) h

end Cylinder

/-- One-dimensional pasting tested against every simplicial space
lifting against vertical deformation retracts and the Segal spines. -/
theorem Graph.pasting_mapping (G : Graph) (T : Diagram) (fib : LiftsRetracts T)
    (loc : Local T) (u : Below U V) :
    Lifts (A := G.generators) (B := full G.nerve) (T.test u) (fun _ _ => trivial) :=
  G.segal_lifts T (Cylinder.of_retracts fib) loc u

end WeakUnits.Pasting
