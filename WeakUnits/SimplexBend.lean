module
public import WeakUnits.LiftedSimplexDiagram

@[expose] public section

/-! # A natural deformation of two simplex coordinates onto their diagonal -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

/-- Increase the second coordinate from the smaller of u and v to v. -/
def bend (u v : Arrow m n) (t : Arrow n 1) : Arrow m n where
  atV i h := if (v.comp t).atV i h = 0 then min (u.atV i h) (v.atV i h) else v.atV i h
  bound i h := by
    split
    · exact Nat.le_trans (Nat.min_le_right _ _) (v.bound i h)
    exact v.bound i h
  mono i j l r h := by
    have a := u.mono i j l r h
    have b := v.mono i j l r h
    have c := (v.comp t).mono i j l r h
    split <;> split <;> omega

theorem begin_same (u v : Arrow m n) :
    bend u v (Cylinder.const 0 n) = bend v u (Cylinder.const 0 n) :=
  Arrow.ext fun i h => Nat.min_comm (u.atV i h) (v.atV i h)

theorem finish_bend (u v : Arrow m n) : bend u v (Cylinder.const 1 n) = v :=
  Arrow.ext fun _ _ => rfl

theorem bend_fixed (u : Arrow m n) (t : Arrow n 1) : bend u u t = u :=
  Arrow.ext fun i h => by
    change (if _ then min (u.atV i h) (u.atV i h) else u.atV i h) = _
    rw [Nat.min_self,ite_self]

theorem bend_pre (f : Arrow l m) (u v : Arrow m n) (t : Arrow n 1) :
    bend (f.comp u) (f.comp v) t = f.comp (bend u v t) := rfl

theorem bend_post (f : Arrow n l) (u v : Arrow m n) (t : Arrow l 1) :
    (bend u v (f.comp t)).comp f = bend (u.comp f) (v.comp f) t := by
  apply Arrow.ext
  intro i h
  change f.atV (if (v.comp (f.comp t)).atV i h = 0 then min (u.atV i h) (v.atV i h)
    else v.atV i h) _ = if (v.comp (f.comp t)).atV i h = 0 then
      min (f.atV _ (u.bound i h)) (f.atV _ (v.bound i h)) else f.atV _ (v.bound i h)
  have same {x y : Nat} {c : x ≤ n} {d : y ≤ n} (q : x = y) : f.atV x c = f.atV y d := by
    cases q
    rfl
  split
  · rcases Nat.le_total (u.atV i h) (v.atV i h) with a | a
    · exact (same (Nat.min_eq_left a)).trans
        (Nat.min_eq_left (f.mono _ _ (u.bound i h) (v.bound i h) a)).symm
    exact (same (Nat.min_eq_right a)).trans
      (Nat.min_eq_right (f.mono _ _ (v.bound i h) (u.bound i h) a)).symm
  rfl

end Total
end
end WeakUnits.Theta.Bisimplex
