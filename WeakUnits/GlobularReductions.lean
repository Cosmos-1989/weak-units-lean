module
public import WeakUnits.FreeDimensions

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

def ReductionTest (S : Support C) (X : SetPre C) :=
  (∀ {x} (a : X.obj x), KeepsGenerators S X a →
    ∀ {g} (f : C.hom g x), S.globe g → ∀ d,
      AtMost S X (X.res f a) d ↔ AtMost S (yo x) f d) ∧
  ∀ {x} (a : X.obj x), ∃ (y : C.Obj) (p : C.hom x y) (b : X.obj y),
    Split p ∧ S.active p ∧ KeepsGenerators S X b ∧ X.res p b = a ∧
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
  obtain ⟨y,p,b,u,v,_,e,_,m,w⟩ := Effective.classification h a
  refine ⟨y,p,b,u,active_of_split _ u,(keeps_iff _).mpr v,e,
    fun q c l k => m q c l ((keeps_iff _).mp k),?_⟩
  intro z c f l r
  obtain ⟨d,k,j,t,_,s⟩ := w c f ((keeps_iff _).mp l) r
  exact ⟨d,k,j,(keeps_iff _).mpr t,fun q a z h => s q a z ((keeps_iff _).mp h)⟩

end WeakUnits.Theta.GlobularTest
