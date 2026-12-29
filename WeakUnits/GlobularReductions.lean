module
public import WeakUnits.FreeDimensions
public import WeakUnits.CollapseDescent

@[expose] public section

/-! # The collapse test in terms of factorizations through lower globes -/

namespace WeakUnits.Theta.GlobularTest
open Site
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {v y u : D.Obj}

/-- Factorization through a globe of dimension at most d. -/
def AtMost (S : Support C) (X : SetPre C) {x} (a : X.obj x) (d : Nat) :=
  ∃ y, S.globe y ∧ S.size y ≤ d ∧ ∃ (f : C.hom x y) (b : X.obj y), X.res f b = a

/-- No generating globe is sent to a lower dimension. -/
def KeepsGenerators (S : Support C) (X : SetPre C) {x} (a : X.obj x) :=
  ∀ {g} (f : C.hom g x), S.globe g → S.inert f → ∀ d,
    AtMost S X (X.res f a) d → S.size g ≤ d

/-- A generator is lowered precisely when the label factors through
a globe of smaller dimension. -/
def Drops (S : Support C) (X : SetPre C) {x} (a : X.obj x) :=
  ∃ d, d < S.size x ∧ AtMost S X a d

/-- The specified generating relations suffice for maps into every
strict Segal target, including targets that have no positivity hypothesis. -/
def UniversalQuotient (S : Support C) (X : SetPre C) {x y}
    (p : C.hom x y) (a : X.obj x) :=
  ∀ (Y : SetPre C), Strict S Y → ∀ b : Y.obj x,
    (∀ {g} (i : C.hom g x), S.globe g → S.inert i →
      Drops S X (X.res i a) → Drops S Y (Y.res i b)) ↔
    ∃ c : Y.obj y, Y.res p c = b ∧ ∀ c', Y.res p c' = b → c' = c

def ReductionTest (S : Support C) (X : SetPre C) :=
  (∀ {x} (a : X.obj x), KeepsGenerators S X a →
    ∀ {g} (f : C.hom g x), S.globe g → ∀ d,
      AtMost S X (X.res f a) d ↔ AtMost S (yo x) f d) ∧
  ∀ {x} (a : X.obj x), ∃ (y : C.Obj) (p : C.hom x y) (b : X.obj y),
    Split p ∧ S.active p ∧ KeepsGenerators S X b ∧ X.res p b = a ∧
    UniversalQuotient S X p a ∧
    (∀ {w} (q : C.hom x w) (c : X.obj w), Split q → KeepsGenerators S X c →
      X.res q c = a → y = w ∧ HEq p q ∧ HEq b c) ∧
    ∀ {z} (c : X.obj z) (f : C.hom x z), KeepsGenerators S X c → X.res f c = a →
      ∃ g : C.hom y z, C.mul p g = f ∧ X.res g c = b ∧ KeepsGenerators S (yo z) g ∧
        ∀ {w} (q : C.hom x w) (e : C.hom w z), Split q →
          KeepsGenerators S (yo z) e → C.mul q e = f → y = w ∧ HEq p q ∧ HEq g e

def FreeReductions (r : ThreeColumns w x)
    (d : GlobeFaces R v y) (f : GlobeFaces R y (w.form (columnRow x 1)))
    (g : GlobeFaces R (w.form (columnRow x 1)) u) :=
  ∀ {O E I J : Type} {a : E → Bool → O}
    {L : SetPre D} {l : NatMap (discrete D O) L} {t : E → L.obj y}, Free d l t a →
    ∀ {b : I → Bool → L.obj y}, Positive d l b →
    ∀ {H : SetPre D} {m : NatMap L H} {s : I → H.obj (w.form (columnRow x 1))},
    Free f m s b → ∀ {c : J → Bool → H.obj (w.form (columnRow x 1))},
    Admissible r f l m c → ∀ {T : SetPre D} {k : NatMap H T} {p : J → T.obj u},
    Free g k p c → ReductionTest R L ∧ ReductionTest R H ∧ ReductionTest R T

open Dimension Collapse
variable {n : Nat} {X : SetPre (theta n)} {z : (theta n).Obj}

theorem atMost_iff (a : X.obj z) (g : (Support.thetaSystem n).globe z) (d : Nat) :
    AtMost (Support.thetaSystem n) X a d ↔ degree X a ≤ d := by
  constructor
  · rintro ⟨y,v,l,p,b,e⟩
    exact Nat.le_trans (min_size a p v b e) l
  intro u
  obtain ⟨k,p,b,_,_,e⟩ := through_globe a g
  exact ⟨_,disk_globe n _,(disk_size _ _ k).symm ▸ u,p,b,e⟩

theorem drops_iff (a : X.obj z) (g : (Support.thetaSystem n).globe z) :
    Drops (Support.thetaSystem n) X a ↔ Quotients.Lowered X a := by
  constructor
  · rintro ⟨d,l,k⟩
    exact Nat.lt_of_le_of_lt ((atMost_iff _ g _).mp k) l
  exact fun h => ⟨_,h,(atMost_iff _ g _).mpr (Nat.le_refl _)⟩

theorem universal {y} {p : (theta n).hom z y} (u : Split p) {a : X.obj z}
    (v : Quotients.Respects X (yo y) a p) (t : Quotients.Respects (yo y) X p a) :
    UniversalQuotient (Support.thetaSystem n) X p a := by
  intro Y k b
  refine Iff.trans ?_ (Quotients.strict_quotient u (a := b) (strict_iff.mp k))
  constructor
  · intro h
    apply Quotients.trans t
    intro g i l r d
    exact (drops_iff _ l).mp (h i l r ((drops_iff _ l).mpr d))
  intro h g i l r d
  exact (drops_iff _ l).mpr (h i l r (v i l r ((drops_iff _ l).mp d)))

theorem all_quotients (n : Nat) {x y} (p : (theta n).hom x y) (u : Split p) :
    UniversalQuotient (Support.thetaSystem n) (yo y) p p :=
  universal u (fun _ _ _ h => h) (fun _ _ _ h => h)

theorem keeps_iff (a : X.obj z) :
    KeepsGenerators (Support.thetaSystem n) X a ↔ OnGenerators X a := by
  constructor
  · intro u g f v h
    exact Nat.le_antisymm
      (min_size _ ((theta n).unit g) v (X.res f a) (X.ident _))
      (u f v h _ ((atMost_iff _ v _).mpr (Nat.le_refl _)))
  intro u g f v h d e
  rw [← u f v h]
  exact (atMost_iff _ v _).mp e

theorem reductions (h : Effective X) : ReductionTest (Support.thetaSystem n) X := by
  constructor
  · intro x a k g f l d
    rw [atMost_iff _ l,atMost_iff (X := yo x) f l d,
      (Effective.composites h a).mp ((keeps_iff _).mp k) f l]
  intro x a
  obtain ⟨y,p,b,u,v,v',e,_,m,w⟩ := Effective.classification h a
  refine ⟨y,p,b,u,active_of_split _ u,(keeps_iff _).mpr v,e,
    universal u (e ▸ Quotients.reflected p v') (e ▸ Quotients.imposed p b),
    fun q c l k => m q c l ((keeps_iff _).mp k),?_⟩
  intro z c f l r
  obtain ⟨d,k,j,t,_,s⟩ := w c f ((keeps_iff _).mp l) r
  exact ⟨d,k,j,(keeps_iff _).mpr t,fun q a z h => s q a z ((keeps_iff _).mp h)⟩

end WeakUnits.Theta.GlobularTest
