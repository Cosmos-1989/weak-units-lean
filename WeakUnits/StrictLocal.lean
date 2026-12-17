module
public import WeakUnits.Height

@[expose] public section

/-! # Strict core labellings on the lower skeleton -/
namespace WeakUnits.Theta
open Site
variable {C : Cat} {S : Support C} {K : SetPre C}

def StrictSegal (S : Support C) (K : SetPre C) :=
  ∀ z, UniqueOn K (S.core z) (full _)

namespace Height
variable (d : Height S)

/-- Only the values of K on lower-dimensional shapes enter the condition
via representable and core restriction. -/
def StrictBelow (K : SetPre C) := ∀ z, d.low z → UniqueOn K (S.core z) (full _)

theorem proper_strict (k : d.StrictBelow K) {z} (l : d.low z) (ng : ¬ S.globe z) :
    UniqueOn K (S.proper z) (full _) := by
  have every (n : Nat) : ∀ x, d.low x → UniqueOn K (S.core x) (S.stage x n) := by
    induction n with
    | zero =>
      intro x _
      rw [S.start]
      exact UniqueOn.refl _ _
    | succ n ih =>
      intro x h
      refine (ih x h).trans ((S.attach x n).uniqueOn ?_)
      intro p
      have m := d.inert p.emb h
      have u := ih p.src m
      simp only [← p.rank,S.finish p.ng] at u
      exact UniqueOn.cancel (top _) u (k p.src m)
  have t := every (S.size z) z l
  rw [S.finish ng] at t
  exact UniqueOn.cancel (top _) t (k z l)

theorem sk_strict (k : d.StrictBelow K) (z) :
    UniqueOn K ((S.core z).inter (d.sk z)) (d.sk z) := by
  apply (d.restricted z).strict
  intro n p
  have u : d.low (S.image p.inc) := p.inside
  rw [(S.embed_eq p.emb).1] at u
  exact d.proper_strict k u p.ng

end Height
end WeakUnits.Theta
