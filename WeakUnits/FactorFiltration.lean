module
public import WeakUnits.Relative
public import WeakUnits.Site

@[expose] public section

/-! # Gluing labels with a fixed image on a filtration by proper factors -/
namespace WeakUnits.Theta.Site

variable {C : Cat} {P X Y : SetPre C} {A B E : Part P} {W : Type} {I : Relative.Order W}

/-- A section outside the base belongs to one open stratum. Its stratum
    precedes every other closed piece that contains the section. -/
structure Filtration (A B : Part P) (I : Relative.Order W) where
  initial : Below A B
  boundary : W → Part P
  piece : W → Part P
  attach : ∀ w, Below (boundary w) (piece w)
  inside : ∀ w, Below (piece w) B
  nested : ∀ {v w}, I.factor v w → Below (piece v) (boundary w)
  meet : ∀ w {x} (s : P.obj x), A.has s → (piece w).has s → (boundary w).has s
  covers : ∀ {x} (s : P.obj x), B.has s → ¬ A.has s →
    ∃ v, (piece v).has s ∧ ¬ (boundary v).has s
  first : ∀ {v w x} (s : P.obj x), (piece v).has s → ¬ (boundary v).has s →
    (piece w).has s → v = w ∨ I.factor v w

namespace Filtration
variable (F : Filtration A B I) (f : NatMap X Y) (a : Label A X) (b : Label B Y)

def row (w : W) (l : Relative.Previous I (fun v => Label (F.piece v) X) w)
    (t : Label (F.piece w) X) : Prop :=
  t.post f = b.restr (F.inside w) ∧
  (∀ {x} (s : P.obj x) h k, t.val s h = a.val s k) ∧
  ∀ v (e : I.factor v w), t.restr (Below.trans (F.nested e) (F.attach w)) = l v e

/-- A union may contain fragments of closed pieces. A label on a fragment
    must agree with the label on every available piece through it. -/
theorem paste (ha : a.post f = b.restr F.initial)
    (i : Below E B) (D : Relative.Family I)
    (lower : ∀ {v x} (s : P.obj x), E.has s → (F.piece v).has s →
      ¬ (F.boundary v).has s → D.has v)
    (t : ∀ v, D.has v → Label (F.piece v) X)
    (ht : ∀ v (h : D.has v), F.row f a b v (fun u k => t u (D.closed k h)) (t v h)) :
    ∃ r : Label E X, r.post f = b.restr i ∧
      (∀ {x} (s : P.obj x) h k, r.val s h = a.val s k) ∧
      ∀ v (e : D.has v) {x} (s : P.obj x) h k, r.val s h = (t v e).val s k := by
  classical
  have value {x} (s : P.obj x) (h : E.has s) :
      ∃ z : X.obj x, f.app z = b.val s (i s h) ∧ (∀ k, z = a.val s k) ∧
        ∀ v (e : D.has v) k, z = (t v e).val s k := by
    by_cases k : A.has s
    · exact ⟨a.val s k,Label.at_eq ha _ k,fun _ => rfl,
        fun v e g => ((ht v e).2.1 s g k).symm⟩
    obtain ⟨v,hv,nv⟩ := F.covers s (i s h) k
    have e := lower s h hv nv
    refine ⟨(t v e).val s hv,Label.at_eq (ht v e).1 _ hv,fun g => (k g).elim,?_⟩
    intro w d hw
    rcases F.first s hv nv hw with rfl | j
    · rfl
    exact (Label.at_eq ((ht w d).2.2 v j) s hv).symm
  refine ⟨⟨fun s h => (value s h).choose, ?_⟩, Label.ext fun s h =>
    (value s h).choose_spec.1,fun s h => (value s h).choose_spec.2.1,
    fun v e {_} s h => (value s h).choose_spec.2.2 v e⟩
  intro x y g s h
  by_cases k : A.has s
  · exact ((value _ (E.stable g h)).choose_spec.2.1 (A.stable g k)).trans
      ((a.natural g s k).trans (congrArg (X.res g) ((value s h).choose_spec.2.1 k).symm))
  obtain ⟨v,hv,nv⟩ := F.covers s (i s h) k
  have e := lower s h hv nv
  exact ((value _ (E.stable g h)).choose_spec.2.2 v e ((F.piece v).stable g hv)).trans
    (((t v e).natural g s hv).trans
      (congrArg (X.res g) ((value s h).choose_spec.2.2 v e hv).symm))

/-- The bottom arrow is held fixed throughout the induction. In a path
    lifting problem it includes any prescribed parameter face. -/
theorem lift (ha : a.post f = b.restr F.initial)
    (step : ∀ w (r : Label (F.boundary w) X),
      r.post f = b.restr (Below.trans (F.attach w) (F.inside w)) →
      ∃ s : Label (F.piece w) X, s.restr (F.attach w) = r ∧ s.post f = b.restr (F.inside w)) :
    ∃ s : Label B X, s.restr F.initial = a ∧ s.post f = b := by
  have recurse (w) (l : Relative.Previous I (fun v => Label (F.piece v) X) w)
      (h : ∀ v (e : I.factor v w), F.row f a b v (Relative.below l e) (l v e)) :
      ∃ s, F.row f a b w l s := by
    have lower : ∀ {v x} (s : P.obj x), (F.boundary w).has s → (F.piece v).has s →
        ¬ (F.boundary v).has s → I.factor v w := by
      intro v x s hs hv nv
      rcases F.first s hv nv (F.attach w s hs) with rfl | e
      · exact (nv hs).elim
      exact e
    obtain ⟨r,hr,br,fr⟩ := F.paste f a b ha (Below.trans (F.attach w) (F.inside w))
      (Relative.factors I w) lower l h
    obtain ⟨s,hs,ps⟩ := step w r hr
    refine ⟨s,ps,?_,?_⟩
    · intro x t ht u
      have j := F.meet w t u ht
      exact (Label.at_eq hs _ j).trans (br t j u)
    · intro v e
      exact Label.ext fun t k => (Label.at_eq hs _ (F.nested e t k)).trans (fr v e _ _ k)
  obtain ⟨s,hs⟩ := Relative.glue I _ (F.row f a b) recurse
  obtain ⟨r,hr,br,_⟩ := F.paste f a b ha (E := B) (fun _ h => h) (Relative.whole I)
    (fun _ _ _ _ => trivial) (fun w _ => s w) (fun v _ => hs v)
  exact ⟨r,Label.ext fun t h => br t (F.initial t h) h,hr⟩

end Filtration

end WeakUnits.Theta.Site
