module
public import WeakUnits.Site

@[expose] public section

/-!
# Closure of the vertical tests
To cancel a smaller inclusion, first extend the comparison between two
solutions on it. A relative cylinder then extends that comparison keeping
its starting endpoint fixed. The other endpoint is the desired solution.
-/
namespace WeakUnits.Theta.Site
variable {C : Cat} {X K L P D : SetPre C} {A B F : Part X}

theorem lift_trans {p : NatMap K L} {h : Below A B} {g : Below B F}
    (l : Lifts p h) (r : Lifts p g) : Lifts p (h.trans g) := by
  intro a b e
  obtain ⟨t,ta,tb⟩ := l a (b.restr g) e
  obtain ⟨s,st,sb⟩ := r t b tb
  exact ⟨s,(congrArg (fun u => Label.restr u h) st).trans ta,sb⟩

/-- The endpoint-pair comparison need not be literally a pullback.
It suffices to supply it with the canonical map from the pullback. -/
structure PathObject (p : NatMap K L) (q : NatMap P D) where
  fst : NatMap D K
  snd : NatMap D K
  over : ∀ {m} (u : P.obj m), p.app (fst.app (q.app u)) = p.app (snd.app (q.app u))
  pair : ∀ {m} (x y : K.obj m), p.app x = p.app y → D.obj m
  left : ∀ {m} (x y : K.obj m) h, fst.app (pair x y h) = x
  right : ∀ {m} (x y : K.obj m) h, snd.app (pair x y h) = y
  natural : ∀ {k m} (b : C.hom k m) (x y : K.obj m) h h',
    pair (K.res b x) (K.res b y) h' = D.res b (pair x y h)
  refl : NatMap K P
  diagonal : ∀ {m} (x : K.obj m), q.app (refl.app x) = pair x x rfl
  extend : ∀ {Y : SetPre C} {U V : Part Y} (u : Below U V), Lifts (q.seq fst) u

/-- If the smaller restriction lifts against the path comparison and the
composite lifts against the given test, then the larger restriction lifts. -/
theorem lift_cancel {p : NatMap K L} {q : NatMap P D} (w : PathObject p q)
    {h : Below A B} {g : Below B F}
    (l : Lifts q h) (r : Lifts p (h.trans g)) : Lifts p g := by
  intro a b e
  obtain ⟨s,sa,sb⟩ := r (a.restr h) b (congrArg (fun z => Label.restr z h) e)
  have base {m} (x : X.obj m) (hx : B.has x) :
      p.app (s.val x (g x hx)) = p.app (a.val x hx) :=
    (Label.at_eq sb x (g x hx)).trans (Label.at_eq e x hx).symm
  let d : Label B D := {
    val x hx := w.pair _ _ (base x hx)
    natural := by
      intro k m i x hx
      have nat (u v : K.obj k) (hu : u = K.res i (s.val x (g x hx)))
          (hv : v = K.res i (a.val x hx)) (eq : p.app u = p.app v) :
          w.pair u v eq = D.res i (w.pair _ _ (base x hx)) := by
        subst u v
        exact w.natural _ _ _ _ _
      exact nat _ _ (s.natural i _ (g x hx)) (a.natural i _ hx) _
  }
  have start : ((a.restr h).post w.refl).post q = d.restr h := by
    apply Label.ext
    intro m x hx
    have t : s.val x (g x (h x hx)) = a.val x (h x hx) := Label.at_eq sa x hx
    have diag (u v : K.obj m) (eq : u = v) (e : p.app u = p.app v) :
        q.app (w.refl.app v) = w.pair u v e := by
      subst u
      exact w.diagonal _
    exact diag _ _ t _
  obtain ⟨t,_,td⟩ := l _ _ start
  have initial : t.post (q.seq w.fst) = s.restr g := by
    apply Label.ext
    intro m x hx
    exact (congrArg (fun z => w.fst.app z) (Label.at_eq td x hx)).trans (w.left _ _ _)
  obtain ⟨u,ut,us⟩ := w.extend g t s initial
  refine ⟨u.post (q.seq w.snd),?_,?_⟩
  · apply Label.ext
    intro m x hx
    exact (congrArg (fun z => w.snd.app (q.app z)) (Label.at_eq ut x hx)).trans
      ((congrArg (fun z => w.snd.app z) (Label.at_eq td x hx)).trans (w.right _ _ _))
  · apply Label.ext
    intro m x hx
    exact (w.over (u.val x hx)).symm.trans ((congrArg (fun z => p.app z)
      (Label.at_eq us x hx)).trans (Label.at_eq sb x hx))

open Pasting.Cylinder
variable {T : Pre C} {Y : Pasting.Simp} {U V : Pasting.Sub Y}

def endpoint (T : Pre C) (U V : Pasting.Sub Y) (i : Fin 2) :
    NatMap (power T (ends U V)) (power T V) where
  app z := {
    val _ h := Pasting.PartialMap.val z _ (onEnd U i h)
    natural f _ h := Pasting.PartialMap.natural z f _ (onEnd U i h) }
  natural _ _ := rfl

def constantPath (T : Pre C) (U V : Pasting.Sub Y) :
    NatMap (power T V) (power T (body U V)) where
  app z := {
    val x hx := Pasting.PartialMap.val z (pr (U := U) x) hx
    natural := by
      intro k m f x hx
      revert hx
      induction x using Quot.inductionOn
      rename_i q
      intro h
      exact Pasting.PartialMap.natural z f q.1 h }
  natural _ _ := rfl

/-- The part of injective fibrancy used in the cancellation argument. -/
def Cylinders (T : Pre C) : Prop :=
  ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y}, Pasting.Below U V →
  ∀ {X : SetPre C} {A B : Part X} (h : Below A B),
    Lifts ((test T (incl U V)).seq (endpoint T U V 0)) h

noncomputable def paths (T : Pre C) (fib : Cylinders T) (u : Pasting.Below U V) :
    PathObject (test T u) (test T (incl U V)) where
  fst := endpoint T U V 0
  snd := endpoint T U V 1
  over := by
    intro m z
    apply Pasting.PartialMap.ext
    intro n x h
    have aux (y w : Piece U n) (e : y = w) (hy : (body U V).has y)
        (hw : (body U V).has w) : Pasting.PartialMap.val z y hy = Pasting.PartialMap.val z w hw := by
      subst w
      rfl
    exact aux _ _ (collapsed x h) (u x h) (u x h)
  pair a b e := pair u a b e
  left a b _ := Pasting.PartialMap.ext fun x h => Pasting.Cylinder.zero a b x h
  right a b e := Pasting.PartialMap.ext fun x h => one u a b e x h
  natural := by
    intro k m f a b e e'
    apply Pasting.PartialMap.ext
    rintro n _ ⟨x,h,hx|hx⟩ <;> subst_vars
    · exact (Pasting.Cylinder.zero (Pasting.PartialMap.post a (T.act f)) (Pasting.PartialMap.post b (T.act f)) x h).trans
        (congrArg (fun t => (T.act f).app t) (Pasting.Cylinder.zero a b x h).symm)
    · exact (one u (Pasting.PartialMap.post a (T.act f)) (Pasting.PartialMap.post b (T.act f)) e' x h).trans
        (congrArg (fun t => (T.act f).app t) (one u a b e x h).symm)
  refl := constantPath T U V
  diagonal := by
    intro m a
    apply Pasting.PartialMap.ext
    rintro n _ ⟨x,h,hx|hx⟩ <;> subst_vars
    · exact (Pasting.Cylinder.zero a a x h).symm
    · exact (one u a a rfl x h).symm
  extend := fun h => fib u h

theorem Exact.cancel (fib : Cylinders T) (incl : Below B F) (left : Exact T A B)
    (both : Exact T A F) : Exact T B F :=
  ⟨incl,fun u => lift_cancel (paths T fib u) (left.choose_spec (Pasting.Cylinder.incl _ _))
    (both.choose_spec u)⟩

theorem Exact.refl (T : Pre C) (A : Part X) : Exact T A A :=
  ⟨fun _ e => e,fun _ a _ e => ⟨a,rfl,e⟩⟩

theorem Exact.trans (ab : Exact T A B) (bc : Exact T B F) : Exact T A F :=
  ⟨Below.trans ab.choose bc.choose,fun u => lift_trans (ab.choose_spec u) (bc.choose_spec u)⟩

end WeakUnits.Theta.Site
