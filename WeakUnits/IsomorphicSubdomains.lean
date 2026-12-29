module
public import WeakUnits.RealHeightChanges

@[expose] public section

/-! # Changing the entire comparison problem by an isomorphism of presheaves -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Site.PathRestriction
variable {C D E : Cat} {V : Pre C} {T : Pre D} {R : Pre E}
    {X : SetPre C} {Y : SetPre D} {Z : SetPre E}
    {A B : Part X}

variable {P : SetPre C} (u : SetIso X P)

def image (a : Part X) : Part P where
  has s := a.has (u.inv.app s)
  stable := by
    intro x y f s h
    rw [u.inv.natural]
    exact a.stable _ h

theorem takesImage (a : Part X) : u.Takes a (image u a) := by
  intro x t
  change a.has t ↔ a.has (u.inv.app (u.to.app t))
  rw [u.left]

def change (V : Pre C) : Domains X V P V where
  part := image u
  full := Part.ext fun _ => Iff.rfl
  union _ _ := Part.ext fun _ => Iff.rfl
  mono i := fun _ h => i _ h
  reflect := by
    intro a b i y t h
    exact (takesImage u b t).mpr (i _ ((takesImage u a t).mp h))
  compare a :=
    { to := ⟨fun p => u.symm.back (SetIso.Takes.reverse (takesImage u a)) p,fun _ _ => rfl⟩
      inv := ⟨fun p => u.back (takesImage u a) p,fun _ _ => rfl⟩
      left := fun p => u.retr (takesImage u a) p
      right := fun p => u.symm.retr (SetIso.Takes.reverse (takesImage u a)) p }
  square _ := rfl

namespace Domains

theorem to_total (I : Domains X V Y T) (p : (space (Site.full X) V).obj 0)
    (q : (space (Site.full Y) T).obj 0)
    (h : ∀ {x} (t : Y.obj x) (w : (I.part (Site.full X)).has t),
      Label.val ((I.compare (Site.full X)).to.app p) t w = Label.val q t trivial) :
    I.total.to.app p = q := by
  have g (B : Part Y) (e : I.part (Site.full X) = B) : ∀ t : (space B T).obj 0,
      (∀ {x} (v : Y.obj x) (w : (I.part (Site.full X)).has v) (r : B.has v),
        Label.val ((I.compare (Site.full X)).to.app p) v w = Label.val t v r) →
      (I.atPart _ e).to.app p = t := by
    subst B
    exact fun _ k => Label.ext fun _ _ => k _ _ _
  exact g _ I.full q (fun t w _ => h t w)

end Domains

end
end WeakUnits.Theta.Positive.PureSite.Extension
