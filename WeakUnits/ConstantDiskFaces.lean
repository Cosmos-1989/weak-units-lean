module
public import WeakUnits.UnitTransportOverGlobe

@[expose] public section

/-! # Join of two units over a prescribed folded boundary -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
variable (r : Disks.Pair n)
variable {X : Pre (theta n)} {Y : Pre (siteCat n)} {m : Nat}

open Pasting.Arc (Rel atEnd Joins)
variable (q : Presents X Y)

abbrev equalSides {D : Part (yo (C := siteCat n) (large r))}
    (l : ∀ i, D.has (x := small r) (face r i)) (b : (space D Y).obj m) :=
  b.val _ (l false) = b.val _ (l true)

theorem on_diagonal
    (g : (space (skin r) Y).obj m) (s : equalSides r (side r) g) :
    ∃ u, g = (diagonal r Y).app u := by
  refine ⟨g.val _ (side r false),detect r fun i => ?_⟩
  refine Eq.trans ?_ (diagonal_value r (Y := Y) (m := m) _ i).symm
  cases i
  · rfl
  exact s.symm

theorem joins_over (k : InjectiveFibrant X) {D : Part (yo (C := siteCat n) (large r))}
    (e : D = skin r) (l : ∀ i, D.has (x := small r) (face r i))
    (g : (space D Y).obj 1) (s : equalSides r l g)
    {a b : (Y.obj (large r)).obj 0} (ha : Identity r q a) (hb : Identity r q b)
    (h₀ : (evaluate Y D).app a = atEnd g 0) (h₁ : (evaluate Y D).app b = atEnd g 1) :
    Joins (evaluate Y D) g a b := by
  subst D
  obtain ⟨u,t⟩ := on_diagonal r g s
  rw [t] at h₀ h₁ ⊢
  exact joins r q k ha hb u (h₀.trans (Pasting.Arc.natural _ _ _).symm)
    (h₁.trans (Pasting.Arc.natural _ _ _).symm)

end Fold

end
end WeakUnits.Theta.Positive.PureSite
