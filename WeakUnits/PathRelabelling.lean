module
public import WeakUnits.PathRetract
public import WeakUnits.InverseFamilies
public import WeakUnits.SiteIso

@[expose] public section

/-! # Isomorphic relative subpresheaves of words -/

namespace WeakUnits.Theta
open Site Positive Positive.PureSite
noncomputable section

namespace Site.SetIso
variable {C : Cat} {P Q : SetPre C} {A B : Part P} {A' B' : Part Q} (f : SetIso P Q)

def along (Z : Pre C) (c : f.Takes A A') : Pasting.Map (space A' Z) (space A Z) :=
  ⟨f.back c,fun _ _ => rfl⟩

/-- Transfer on a pair of arbitrary subpresheaves. The larger of the two
need not be the whole source. -/
theorem paths_on (Z : Pre C) (c : f.Takes A A') (d : f.Takes B B')
    (k : Below A B) (k' : Below A' B') (e : Fin 2 → (space B Z).obj 0)
    (a : ∀ e', PathRestriction.All (select Z k') e') :
    PathRestriction.All (select Z k) e :=
  PathRestriction.of_retract (q := select Z k') (f.symm.along Z d.reverse)
    (f.symm.along Z c.reverse) (f.along Z d) (f.along Z c)
    (fun _ => rfl) (fun _ => rfl) (fun _ => f.retr d _) (fun _ => f.retr c _) e (a _)

end Site.SetIso

namespace Positive.PureSite.Term
variable {n : Nat} {P Q : SetPre (siteCat n)} {D : Cell P → Prop}

theorem takes_inverse (f : SetIso P Q) (h : Closed D) :
    f.Takes (sections h) (sections (closed_inverse f.inv h)) := by
  intro a t
  have l (w : ¬ low n a) : f.inv.app (total w (f.to.app t)) = total w t :=
    (natural_total f.inv w _).trans (congrArg (total w) (f.left t))
  exact ⟨fun k => ⟨k.1,fun w => (congrArg D (l w).symm).mp (k.2 w)⟩,
    fun k => ⟨k.1,fun w => (congrArg D (l w)).mp (k.2 w)⟩⟩

end Positive.PureSite.Term

end
end WeakUnits.Theta
