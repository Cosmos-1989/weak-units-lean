module
public import WeakUnits.SiteLifting

@[expose] public section

/-!
# Attaching cells with varying domains

On the complement of the attaching part there must be a unique cell
and a unique section in it. On the attaching part arbitrarily many
identifications are allowed, including identifications within one cell.
-/
namespace WeakUnits.Theta.Site
variable {C : Cat} {X K L : SetPre C} {A B : Part X} {I : Type}

structure Attachment (A B : Part X) (Y : I → SetPre C) (U : ∀ i, Part (Y i)) where
  atCell : ∀ i, NatMap (Y i) X
  old : Below A B
  land : ∀ {x} i (s : (Y i).obj x), B.has ((atCell i).app s)
  boundary : ∀ {x} i (s : (Y i).obj x), A.has ((atCell i).app s) ↔ (U i).has s
  cover : ∀ {x} (s : X.obj x), B.has s → ¬ A.has s →
    ∃ i, ∃ t : (Y i).obj x, (atCell i).app t = s
  separate : ∀ {x} i j (s : (Y i).obj x) (t : (Y j).obj x),
    ¬ (U i).has s → ¬ (U j).has t → (atCell i).app s = (atCell j).app t →
      (⟨i,s⟩ : Σ k, (Y k).obj x) = ⟨j,t⟩

namespace Attachment
variable {Y : I → SetPre C} {U : ∀ i, Part (Y i)} (D : Attachment A B Y U)
  (a : Label A K) (b : ∀ i, Label (full (Y i)) K)

def Agrees : Prop := ∀ {x} i (s : (Y i).obj x) (h : (U i).has s),
  a.val ((D.atCell i).app s) ((D.boundary i s).2 h) = (b i).val s trivial

def Extends (l : Label B K) : Prop := l.restr D.old = a ∧
  ∀ {x} i (s : (Y i).obj x), l.val ((D.atCell i).app s) (D.land i s) = (b i).val s trivial

/-- The map out of the union is uniquely determined by its restrictions. -/
theorem pushout (agree : D.Agrees a b) :
    ∃ l : Label B K, D.Extends a b l ∧ ∀ l', D.Extends a b l' → l' = l := by
  classical
  have repr {x} (s : X.obj x) (h : B.has s) (e : ¬ A.has s) :
      ∃ q : Σ i, (Y i).obj x, (D.atCell q.1).app q.2 = s := by
    obtain ⟨i,t,rfl⟩ := D.cover s h e
    exact ⟨⟨i,t⟩,rfl⟩
  let read {x} (q : Σ i, (Y i).obj x) := (b q.1).val q.2 trivial
  let val {x} (s : X.obj x) (h : B.has s) :=
    if e : A.has s then a.val s e else read (Classical.choose (repr s h e))
  have old {x} (s : X.obj x) (h : A.has s) : val s (D.old s h) = a.val s h :=
    dite_eq_left h
  have cell {x} i (s : (Y i).obj x) :
      val ((D.atCell i).app s) (D.land i s) = (b i).val s trivial := by
    by_cases h : A.has ((D.atCell i).app s)
    · exact (old _ h).trans (agree i s ((D.boundary i s).mp h))
    unfold val
    rw [dite_eq_right h]
    let w := repr _ (D.land i s) h
    let q := Classical.choose w
    have e : (D.atCell q.1).app q.2 = (D.atCell i).app s := Classical.choose_spec w
    have z : ¬ (U q.1).has q.2 := fun u => h (e ▸ (D.boundary q.1 q.2).mpr u)
    exact congrArg read (D.separate q.1 i q.2 s z (fun u => h ((D.boundary i s).mpr u)) e)
  have nat {x y} (f : C.hom x y) (s : X.obj y) (h : B.has s) :
      val (X.res f s) (B.stable f h) = K.res f (val s h) := by
    by_cases e : A.has s
    · exact (old _ (A.stable f e)).trans ((a.natural f s e).trans
        (congrArg (K.res f) (old _ e).symm))
    obtain ⟨i,t,rfl⟩ := D.cover s h e
    have move (w : X.obj x) (hw : B.has w) (eq : (D.atCell i).app ((Y i).res f t) = w) :
        val w hw = K.res f (val ((D.atCell i).app t) h) := by
      subst w
      exact (cell i _).trans (((b i).natural f t trivial).trans
        (congrArg (K.res f) (cell i t).symm))
    exact move _ (B.stable f h) ((D.atCell i).natural f t)
  refine ⟨⟨val,nat⟩,⟨Label.ext old,cell⟩,?_⟩
  intro l hl
  apply Label.ext
  intro x s hs
  by_cases h : A.has s
  · exact (Label.at_eq hl.1 s h).trans (old _ h).symm
  obtain ⟨i,t,rfl⟩ := D.cover s hs h
  exact (hl.2 i t).trans (cell i t).symm

theorem lifting {p : NatMap K L} (h : ∀ i, Lifts p (top (U i))) :
    Lifts p D.old := by
  intro u v e
  let sides (i : I) : Label (U i) K :=
    { val := fun t ht => u.val _ ((D.boundary i t).mpr ht)
      natural := fun f t ht => (u.congr _ (A.stable f ((D.boundary i t).mpr ht))
        ((D.atCell i).natural f t)).trans (u.natural f _ _) }
  let cells (i : I) : Label (full (Y i)) L :=
    { val := fun t _ => v.val _ (D.land i t)
      natural := fun f t _ => (v.congr _ (B.stable f (D.land i t))
        ((D.atCell i).natural f t)).trans (v.natural f _ _) }
  have fill (i : I) := h i (sides i) (cells i)
    (Label.ext fun t ht => Label.at_eq e _ ((D.boundary i t).mpr ht))
  let g (i : I) := Classical.choose (fill i)
  have ok (i : I) : (g i).restr (top (U i)) = sides i ∧ (g i).post p = cells i :=
    Classical.choose_spec (fill i)
  obtain ⟨s,hs,_⟩ := D.pushout u g (fun i _ ht => (Label.at_eq (ok i).1 _ ht).symm)
  refine ⟨s,hs.1,?_⟩
  apply Label.ext
  intro x t ht
  by_cases a : A.has t
  · exact (congrArg (fun r => p.app r) (Label.at_eq hs.1 t a)).trans (Label.at_eq e t a)
  obtain ⟨i,t,rfl⟩ := D.cover t ht a
  exact (congrArg (fun r => p.app r) (hs.2 i t)).trans (Label.at_eq (ok i).2 t trivial)

include D in
theorem exact {T : Pre C} (h : ∀ i, Exact T (U i) (full _)) : Exact T A B :=
  ⟨D.old,fun u => D.lifting (fun i => (h i).choose_spec u)⟩

end Attachment
end WeakUnits.Theta.Site
