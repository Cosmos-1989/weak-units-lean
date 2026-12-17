module
public import WeakUnits.PastingNerve

@[expose] public section

/-!
# Testing the attachment by actual lifting problems

The syntactic certificate in Pasting.lean implies a lifting property.
The tests are maps of simplicial sets with relative path objects. A lift
against the endpoint-pair test constructs a homotopy between two lifts,
and triviality of initial-point evaluation extends it relative to the
larger domain. This implements right cancellation without assuming
that an arbitrary right lifting property is closed under cancellation.

The intended application uses cotensors of a fibrant Segal diagram by
simplicial inclusions in the space variable. The result here is abstract
over the tests and uses no model structure.
-/
namespace WeakUnits.Pasting

variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}

def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]

def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]

def PartialMap.pull (f : PartialMap A K) (g : Map Y X)
    (h : ∀ {m} (y : Y.obj m), U.has y → A.has (g.app y)) : PartialMap U K where
  val y e := f.val (g.app y) (h y e)
  natural b y hy := by
    have step (z) (hz : A.has z) (e : z = X.act b (g.app y)) :
        f.val z hz = K.act b (f.val (g.app y) (h y hy)) := by
      subst z
      exact f.natural b _ _
    exact step _ (h _ (U.stable b hy)) (g.natural b y)

def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)

theorem Below.trans (h : Below A B) (g : Below B C) : Below A C :=
  fun x a => g x (h x a)

theorem reflexive (A : Sub X) : Below A A := fun _ h => h

/-- Right lifting property of p against the inclusion h. -/
def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b

theorem lift_trans {p : Map K L} {h : Below A B} {g : Below B C}
    (l : Lifts p h) (r : Lifts p g) : Lifts p (h.trans g) := by
  intro a b e
  obtain ⟨t,ta,tb⟩ := l a (b.restr g) e
  obtain ⟨s,st,sb⟩ := r t b tb
  exact ⟨s,(congrArg (fun u => PartialMap.restr u h) st).trans ta,sb⟩

/-- The endpoint-pair comparison need not be literally a pullback.
It suffices to supply it with the canonical map from the pullback. -/
structure PathObject (p : Map K L) (q : Map P D) where
  fst : Map D K
  snd : Map D K
  over : ∀ {m} (u : P.obj m), p.app (fst.app (q.app u)) = p.app (snd.app (q.app u))
  pair : ∀ {m} (x y : K.obj m), p.app x = p.app y → D.obj m
  left : ∀ {m} (x y : K.obj m) h, fst.app (pair x y h) = x
  right : ∀ {m} (x y : K.obj m) h, snd.app (pair x y h) = y
  natural : ∀ {k m} (b : Arrow k m) (x y : K.obj m) h h',
    pair (K.act b x) (K.act b y) h' = D.act b (pair x y h)
  refl : Map K P
  diagonal : ∀ {m} (x : K.obj m), q.app (refl.app x) = pair x x rfl
  extend : ∀ {Y : Simp} {U V : Sub Y} (u : Below U V), Lifts (q.thenMap fst) u

theorem val_eq {f g : PartialMap A K} (e : f = g) {m} (x : X.obj m) (h : A.has x) :
    f.val x h = g.val x h := congrArg (fun u => u.val x h) e

/-- If the smaller restriction lifts against the path comparison and the
composite lifts against the given test, then the larger restriction lifts. -/
theorem lift_cancel {p : Map K L} {q : Map P D} (w : PathObject p q)
    {h : Below A B} {g : Below B C}
    (l : Lifts q h) (r : Lifts p (h.trans g)) : Lifts p g := by
  intro a b e
  obtain ⟨s,sa,sb⟩ := r (a.restr h) b (congrArg (fun z => PartialMap.restr z h) e)
  have base {m} (x : X.obj m) (hx : B.has x) :
      p.app (s.val x (g x hx)) = p.app (a.val x hx) :=
    (val_eq sb x (g x hx)).trans (val_eq e x hx).symm
  let d : PartialMap B D := {
    val x hx := w.pair _ _ (base x hx)
    natural := by
      intro k m i x hx
      have nat (u v : K.obj k) (hu : u = K.act i (s.val x (g x hx)))
          (hv : v = K.act i (a.val x hx)) (eq : p.app u = p.app v) :
          w.pair u v eq = D.act i (w.pair _ _ (base x hx)) := by
        subst u v
        exact w.natural _ _ _ _ _
      exact nat _ _ (s.natural i _ (g x hx)) (a.natural i _ hx) _
  }
  have start : ((a.restr h).post w.refl).post q = d.restr h := by
    apply PartialMap.ext
    intro m x hx
    have t : s.val x (g x (h x hx)) = a.val x (h x hx) := val_eq sa x hx
    have diag (u v : K.obj m) (eq : u = v) (e : p.app u = p.app v) :
        q.app (w.refl.app v) = w.pair u v e := by
      subst u
      exact w.diagonal _
    exact diag _ _ t _
  obtain ⟨t,_,td⟩ := l _ _ start
  have initial : t.post (q.thenMap w.fst) = s.restr g := by
    apply PartialMap.ext
    intro m x hx
    exact (congrArg (fun z => w.fst.app z) (val_eq td x hx)).trans (w.left _ _ _)
  obtain ⟨u,ut,us⟩ := w.extend g t s initial
  refine ⟨u.post (q.thenMap w.snd),?_,?_⟩
  · apply PartialMap.ext
    intro m x hx
    exact (congrArg (fun z => w.snd.app (q.app z)) (val_eq ut x hx)).trans
      ((congrArg (fun z => w.snd.app z) (val_eq td x hx)).trans (w.right _ _ _))
  · apply PartialMap.ext
    intro m x hx
    exact (w.over (u.val x hx)).symm.trans ((congrArg (fun z => p.app z)
      (val_eq us x hx)).trans (val_eq sb x hx))

theorem lift_attach {p : Map K L} {I : Type}
    (e : Attachment A B U V I) (u : Below U V) (test : Lifts p u) :
    Lifts p e.old := by
  intro a b h
  let side (i : I) : PartialMap U K := a.pull (e.maps i)
    (fun y hy => (e.boundary i y (u y hy)).2 hy)
  let cell (i : I) : PartialMap V L := b.pull (e.maps i) (e.land i)
  have squares (i : I) : (side i).post p = (cell i).restr u := by
    apply PartialMap.ext
    intro m y hy
    exact val_eq h _ ((e.boundary i y (u y hy)).2 hy)
  let g i := Classical.choose (test (side i) (cell i) (squares i))
  have lin (i : I) : (g i).restr u = side i ∧ (g i).post p = cell i :=
    Classical.choose_spec (test (side i) (cell i) (squares i))
  obtain ⟨s,hs,_⟩ := e.pushout u a g
    (fun i y hy => (val_eq (lin i).1 y hy).symm)
  refine ⟨s, PartialMap.ext hs.1, ?_⟩
  apply PartialMap.ext
  intro m x hx
  by_cases ha : A.has x
  · exact (congrArg (fun t => p.app t) (hs.1 x ha)).trans (val_eq h x ha)
  obtain ⟨i,y,hy,rfl⟩ := e.cover x hx ha
  exact (congrArg (fun t => p.app t) (hs.2 i y hy)).trans (val_eq (lin i).2 y hy)

/-- Sequential gluing of lifts. A simplex can first appear at any stage,
and all choices of stage yield the same value. -/
theorem lift_union {p : Map K L} (F : Nat → Sub X) (step : ∀ n, Below (F n) (F (n+1)))
    (sub : ∀ n, Below (F n) C)
    (exhaust : ∀ {m} (x : X.obj m), C.has x → ∃ n, (F n).has x)
    (lift : ∀ n, Lifts p (step n)) : Lifts p (sub 0) := by
  intro a b h
  let Stage (n : Nat) := {s : PartialMap (F n) K // s.post p = b.restr (sub n)}
  have extend (n : Nat) (s : Stage n) :
      ∃ t : Stage (n+1), t.val.restr (step n) = s.val := by
    obtain ⟨t,ht,hb⟩ := lift n s.val (b.restr (sub (n+1))) s.property
    exact ⟨⟨t,hb⟩,ht⟩
  let tower : ∀ n, Stage n := Nat.rec (motive := Stage)
    ⟨a,h⟩ (fun n s => Classical.choose (extend n s))
  have succ (n : Nat) : (tower (n+1)).val.restr (step n) = (tower n).val :=
    Classical.choose_spec (extend n (tower n))
  have inc {i j : Nat} (e : i ≤ j) : Below (F i) (F j) := by
    induction e with
    | refl => exact reflexive _
    | step _ ih => exact ih.trans (step _)
  have compat {i j : Nat} (e : i ≤ j) : (tower j).val.restr (inc e) = (tower i).val := by
    induction e with
    | refl => rfl
    | step h' ih =>
      exact (congrArg (fun z => PartialMap.restr z (inc h')) (succ _)).trans ih
  let val {m} (x : X.obj m) (hx : C.has x) :=
    (tower (Classical.choose (exhaust x hx))).val.val x (Classical.choose_spec (exhaust x hx))
  have val_stage {m} (x : X.obj m) (hx : C.has x) (n) (hn : (F n).has x) :
      val x hx = (tower n).val.val x hn := by
    let j := Classical.choose (exhaust x hx)
    have hj : (F j).has x := Classical.choose_spec (exhaust x hx)
    rcases Nat.le_total j n with e|e
    · exact (val_eq (compat e) x hj).symm
    · exact val_eq (compat e) x hn
  have nat {k m} (f : Arrow k m) (x : X.obj m) (hx : C.has x) :
      val (X.act f x) (C.stable f hx) = K.act f (val x hx) := by
    obtain ⟨n,hn⟩ := exhaust x hx
    exact (val_stage _ (C.stable f hx) n ((F n).stable f hn)).trans
      (((tower n).val.natural f x hn).trans (congrArg (K.act f) (val_stage x hx n hn).symm))
  refine ⟨⟨val,nat⟩, PartialMap.ext (fun x hx => val_stage x (sub 0 x hx) 0 hx), ?_⟩
  apply PartialMap.ext
  intro m x hx
  obtain ⟨n,hn⟩ := exhaust x hx
  exact (congrArg (fun z => p.app z) (val_stage x hx n hn)).trans
    (val_eq (tower n).property x hn)

/-- A class of tests admitting relative path comparisons. Neither
cancellation nor lifting against the path-category inclusion is assumed. -/
structure Tests where
  selected : ∀ {K L : Simp}, Map K L → Prop
  spineLift : ∀ {K L : Simp} (p : Map K L), selected p →
    ∀ n, Lifts p (Segal.basic n).mono
  path : ∀ {K L : Simp} (p : Map K L), selected p →
    ∃ (P D : Simp) (q : Map P D), selected q ∧ Nonempty (PathObject p q)

/-- Soundness of all certificate rules for the lifting interpretation. -/
theorem Segal.lifting (h : Segal X A B) (tests : Tests) {p : Map K L}
    (hp : tests.selected p) : Lifts p h.mono := by
  induction h generalizing K L with
  | same => exact fun a _ e => ⟨a,rfl,e⟩
  | basic n => exact tests.spineLift p hp n
  | trans _ _ ih jh => exact lift_trans (ih hp) (jh hp)
  | cancel _ _ _ ih jh =>
    obtain ⟨_,_,_,hq,⟨w⟩⟩ := tests.path p hp
    exact lift_cancel w (ih hq) (jh hp)
  | attach t e ih => exact lift_attach e t.mono (ih hp)
  | union F step sub exh ih =>
    exact lift_union F (fun n => (step n).mono) sub exh (fun n => ih n hp)

/-- Lifting against the inclusion of the generators in the entire
path-category nerve, uniformly for all selected maps. -/
theorem Graph.pasting_lifts (G : Graph) (tests : Tests) {p : Map K L}
    (hp : tests.selected p) :
    Lifts (A := G.generators) (B := full G.nerve) p (fun _ _ => trivial) :=
  (Graph.pasting G).2.lifting tests hp

end WeakUnits.Pasting
