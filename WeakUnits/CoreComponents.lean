module
public import WeakUnits.ComponentPresheaf
public import WeakUnits.StrictLocal

@[expose] public section

/-! # Taking connected components on a globular core

For every proper inclusion of globes the smaller shape is discrete.
It follows that any choices of lifts at the individual globes agree
on their overlaps. Extension to all sections uses the least support.
-/
namespace WeakUnits.Theta.Support
open Site
open Pasting (TrivialFibration PartialMap)
variable {C : Cat} {x y z : C.Obj} {S : Support C} {M K L : SetPre C}
    {X : Pre C}

theorem principal_pre (S : Support C) (a : C.hom x y) (b : C.hom y z)
    {g : C.hom (S.image (C.mul a b)) (S.image b)}
    (k : C.mul g (S.embed b) = S.embed (C.mul a b)) :
    C.mul (S.principal (C.mul a b)) g = C.mul a (S.principal b) := by
  apply S.mono (S.spec b).2.1
  rw [C.assoc,k,(S.spec _).2.2,C.assoc,(S.spec b).2.2]

theorem coreAt (S : Support C) {f : C.hom x z} (u : S.inert f) (h : S.globe x) :
    (S.core z).has f := by
  change S.globe (S.image f)
  rw [(S.embed_eq u).1]
  exact h

/-- Two simultaneous extension requirements, of which the second
determines each restriction to a proper face of a globe. -/
theorem coreLift (p : NatMap M K) (q : NatMap M L)
    (a : Label (S.core z) K) (b : Label (S.core z) L)
    (fg : ∀ {x} (f : C.hom x z) (u : S.inert f) (h : S.globe x),
      ∃ t, p.app t = a.val f (S.coreAt u h) ∧ q.app t = b.val f (S.coreAt u h))
    (inj : ∀ {x y} (f : C.hom x y), S.inert f → S.globe y → S.size x < S.size y →
      Function.Injective (@q.app x)) :
    ∃ r : Label (S.core z) M, r.post p = a ∧ r.post q = b := by
  let t {x} (f : C.hom x z) (u : S.inert f) (h : S.globe x) := (fg f u h).choose
  have comp {x y} (f : C.hom x z) (g : C.hom y z) (u : S.inert f) (v : S.inert g)
      (h : S.globe x) (k : S.globe y) (i : C.hom x y) (w : S.inert i)
      (e : C.mul i g = f) : t f u h = M.res i (t g v k) := by
    rcases Nat.eq_or_lt_of_le (S.le w) with l|l
    · obtain ⟨rfl,m⟩ := S.rigid w l
      cases eq_of_heq m
      rw [C.left] at e
      subst f
      exact (M.ident _).symm
    apply inj i w k l
    rw [q.natural]
    exact (fg f u h).choose_spec.2.trans ((b.congr _ _ e.symm).trans
      ((b.natural i _ _).trans (congrArg _ (fg g v k).choose_spec.2.symm)))
  let r : Label (S.core z) M :=
    { val := fun f h => M.res (S.principal f) (t (S.embed f) (S.spec f).2.1 h)
      natural := by
        intro x y f g h
        obtain ⟨d,w,e⟩ := S.pre f g
        have c := comp _ _ (S.spec (C.mul f g)).2.1 (S.spec g).2.1 (S.subglobe w h) h d w e
        exact (congrArg (M.res (S.principal (C.mul f g))) c).trans
          ((M.comp _ _ _).trans ((congrArg (fun u => M.res u _) (S.principal_pre f g e)).trans
            (M.comp _ _ _).symm)) }
  refine ⟨r,Label.ext ?_,Label.ext ?_⟩
  · intro x f h
    exact (p.natural (S.principal f) _).trans ((congrArg _ (fg _ (S.spec f).2.1 h).choose_spec.1).trans
      ((a.natural _ _ _).symm.trans (a.congr _ _ (S.spec f).2.2)))
  intro x f h
  exact (q.natural (S.principal f) _).trans ((congrArg _ (fg _ (S.spec f).2.1 h).choose_spec.2).trans
    ((b.natural _ _ _).symm.trans (b.congr _ _ (S.spec f).2.2)))

structure GlobularZero (S : Support C) (X : Pre C) : Prop where
  cells : ∀ x, S.globe x → Pasting.Truncated (X.obj x)
  faces : ∀ {x y} (f : C.hom x y), S.inert f → S.globe y → S.size x < S.size y →
    ∀ n, Function.Injective (@(X.toPi.val x).app n)

theorem GlobularZero.core (k : S.GlobularZero X) (z) : ZeroOn X (S.core z) := by
  intro P U V i a b e
  have g := congrArg Label.unpack e
  obtain ⟨r,l,m⟩ := coreLift (test X i) (X.toPi.power V)
    (Label.unpack a) (Label.unpack b)
    (fun f u h => k.cells _ h i _ _ (Label.at_eq g f (S.coreAt u h)))
    (fun {_ _} f w h t {_ _} eq => PartialMap.ext fun s j =>
      k.faces f w h t _ (congrArg (fun p => PartialMap.val p s j) eq))
  exact ⟨r.pack,congrArg Label.pack l,congrArg Label.pack m⟩

theorem GlobularZero.strict (k : S.GlobularZero X) (h : S.Segal X) :
    X.Truncated ∧ StrictSegal S X.pi :=
  ⟨fun z => (ZeroOn.local (k.core z) (h z)).1,fun z => (ZeroOn.local (k.core z) (h z)).2⟩

end WeakUnits.Theta.Support
