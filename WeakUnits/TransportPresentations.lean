module
public import WeakUnits.PresentationRank

@[expose] public section

/-! # Graded proper factors and their presentation categories on an isomorphic presheaf -/
namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Ordinary Bar
noncomputable section
variable {n : Nat} {P Q : SetPre (siteCat n)}
    {J K : Category.{0,0}} {p : Cell P} {q : Cell Q}

structure PresentationData (G : Cell P → Prop) where
  grade : Grading G
  connected : ∀ p, ¬ G p → HasRoutes p
  paths : n = 1 → ∀ p, ¬ G p → Nonempty (Contracts (presentations p))

namespace PresentationData
variable {G : Cell P → Prop} {H : Cell Q → Prop}

def transport (w : PresentationData G) (u : SetIso P Q)
    (m : ∀ x, G x ↔ H (u.to.app x)) : PresentationData H where
  grade := w.grade.across u m
  connected q h := by
    have a := m (u.inv.app q)
    rw [u.right] at a
    exact (routes_iff u.symm q).mpr (w.connected _ fun g => h (a.mp g))
  paths e q h := by
    have a := m (u.inv.app q)
    rw [u.right] at a
    exact (contracts_iff u.symm q).mpr (w.paths e _ fun g => h (a.mp g))

theorem exact_transport (w : PresentationData G) (u : SetIso P Q)
    (m : ∀ x, G x ↔ H (u.to.app x)) (p : Cell P) :
    (w.transport u m).grade.count (u.to.app p) = w.grade.count p ∧
      ∀ q, ((w.transport u m).grade.minimal (u.to.app p)).old (u.to.app q) ↔
        (w.grade.minimal p).old q := by
  exact ⟨congrArg w.grade.count (u.left p), fun q => (factor_iff u q p).symm⟩

end PresentationData

end
end WeakUnits.Theta.Positive.PureSite.Term
