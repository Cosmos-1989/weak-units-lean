module
public import WeakUnits.MovingLabel

@[expose] public section

/-! # Preservation of paths to degeneracies under every operation in the selected family -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {L : Layer A.next} (N : Mark M.inside L)
    {X : Pre (theta (n+1))} (p : Values (M.select G h) X)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    {x y z : A.X a}

variable {D : Disks.Pair n} {Z : Pasting.Simp} {E : Boundary (restrict (site n).step X) Z}

theorem top_moves (g : E.Good (Support.thetaSystem (n+1))) (hi : i.val = d)
    (t : Couple G D (Ends x y)) (v : Couple G D (Ends y z))
    (l : t.Moves (M.down G h p)) (r : v.Moves (M.down G h p)) :
    (Couple.mul (G := G) (.top hi x y z) t v).Moves (M.down G h p) := by
  refine Twin.Motion.congr
    (Twin.composite (M.both_faces G h p t v) ?_ g D.faces.embedded D.split)
    (M.at₃ G h p _ _ _ _ hi) (M.at₃ G h p _ _ _ _ hi)
  intro j
  have q : j = 0 ∨ j = 1 := by omega
  rcases q with rfl|rfl
  · exact Twin.Motion.congr l (M.at₁ G h p _ _ t.bot v.bot).symm
      (M.at₁ G h p _ _ t.top v.top).symm
  exact Twin.Motion.congr r (M.at₂ G h p _ _ t.bot v.bot).symm
    (M.at₂ G h p _ _ t.top v.top).symm

theorem down_paired (g : E.Good (Support.thetaSystem (n+1))) (q : p.Paired) :
    (M.down G h p).Paired := by
  intro D i a b c k u v l r
  cases k with
  | top w => exact M.top_moves G h p g w u v l r
  | low k x y z t =>
    refine (M.moves_iff G h p _).mpr ?_
    have e := q k (M.raise G h u) (M.raise G h v) l r
    exact Couple.congr e
      ((F.graph (x := D.low) (M.face.joint (.low k x y z t)) u.base v.base).1 k).symm
      ((F.graph (x := D.high) (M.face.joint (.low k x y z t)) u.cell v.cell).1 k).symm

end Mark
end
end Family
end WeakUnits.Cells
