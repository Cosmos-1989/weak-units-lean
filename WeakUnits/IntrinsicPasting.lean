module
public import WeakUnits.IntrinsicVolumes

@[expose] public section

/-! # Pasting in arbitrary free strict models on Θ₄ -/
namespace WeakUnits.Rewriting
open Theta Site Interval Enriched Boundary Computad Construction
open Theta.GlobularTest
noncomputable section
namespace IntrinsicTower
variable {O E I J : Type} {P : Rules} {Z : Three P} {C : Computad Z}
open Computad.HorizontalScreen

/-- Theorem 1.3 in intrinsic form. The quantifiers range over arbitrary
sets of generators, with the lower models specified by universal
properties and the fullness of each side detected on three columns. -/
theorem tower : Tower row faces₁ faces₂ faces₃ := by
  constructor
  · intro O E a
    let G := stageOne a
    exact G.first.rebase_attaches faces₁ (SetIso.refl G.zero) G.strict_one (first_sides a)
  · intro O E a L l t v B b k
    let G := stageOne a
    obtain ⟨q,m,_⟩ := G.first.rebase_comparison faces₁ (SetIso.refl G.zero)
      G.strict_one (first_sides a) v
    let j := push_positive q (show l.seq q.to = G.first.inc from m) k
    let D := stageTwo (a := a) j
    exact D.second.rebase_attaches faces₂ q D.strict_two (second_sides (a := a) j)
  intro O E a L l t v B b k H m s g J c f
  let G := stageOne a
  obtain ⟨q,u,_⟩ := G.first.rebase_comparison faces₁ (SetIso.refl G.zero)
    G.strict_one (first_sides a) v
  have u' : l.seq q.to = G.first.inc := u
  let j := push_positive q u' k
  let D := stageTwo (a := a) j
  obtain ⟨r,y,_⟩ := D.second.rebase_comparison faces₂ q D.strict_two (second_sides (a := a) j) g
  let w := push_admissible q r u' y f
  let V := stageThree (C := D) w
  exact V.third.rebase_attaches faces₃ r V.strict_three (third_sides (C := D) w)

end IntrinsicTower
end
end WeakUnits.Rewriting
