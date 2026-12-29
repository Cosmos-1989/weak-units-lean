module
public import WeakUnits.PrincipalReduction
public import WeakUnits.WreathSieves

@[expose] public section

/-! # Every generating globe lifts inertly through a collapse -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

section
variable {C : Cat} {U V : Shape C} {a : C.Obj} {k l : Nat}

theorem positions {s : Arrow l k} {p : Arrow k l} (e : Sec s p)
    {i j} (h : Cross p i j) :
    p.atV i.val (Nat.le_of_lt i.isLt) = j.val ∧
      p.atV (i.val+1) i.isLt = j.val+1 := by
  have r := h.1
  have t := h.2
  have bnd := p.bound (i.val+1) i.isLt
  have u : Cross p i ⟨p.atV i.val (Nat.le_of_lt i.isLt),by omega⟩ :=
    ⟨Nat.le_refl _,Nat.lt_of_le_of_lt r t⟩
  have v : Cross p i ⟨p.atV (i.val+1) i.isLt - 1,by omega⟩ := ⟨by dsimp; omega,by dsimp; omega⟩
  have b := congrArg Fin.val (unique_hit e u h)
  have c := congrArg Fin.val (unique_hit e v h)
  exact ⟨b,by dsimp at c; omega⟩

theorem edge_comp {p : Hom U V} (hp : Split (C := wreath C) p)
    {i : Fin U.len} {j : Fin V.len} (h : Cross p.outer i j) (f : C.hom a (U.slot i)) :
    mul (edge i f) p = edge j (C.mul f (p.inner i j h)) := by
  obtain ⟨s,e⟩ := hp
  have l := positions (asSec e) h
  refine Hom.ext (Arrow.ext ?_) ?_
  · intro k hk
    change k ≤ 1 at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact l.1
    exact l.2
  intro k t b c
  obtain rfl := edge_unique j c
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact component _ _ _ _ _ (hit_edge i f) h _

end

theorem lift_globe (p : (theta n).hom x y) (hp : Split p)
    (u : (theta n).hom g y) (hg : (Support.thetaSystem n).globe g)
    (hu : (Support.thetaSystem n).inert u) :
    ∃ v : (theta n).hom g x, (Support.thetaSystem n).inert v ∧ (theta n).mul v p = u := by
  induction n with
  | zero => exact ⟨(),trivial,rfl⟩
  | succ n ih =>
    change Shape (theta n) at x y g
    change Hom x y at p
    change Hom g y at u
    obtain ⟨s,e⟩ := hp
    change Hom y x at s
    change mul s p = unit y at e
    rcases globe_cases g hg with rfl|⟨a,ha,rfl⟩
    · refine ⟨mul u s,?_,?_⟩
      · rw [point_repr (mul u s)]
        exact vertex_inert _ _ _
      change mul (mul u s) p = u
      rw [assoc,e]
      exact (wreath (theta n)).right u
    obtain ⟨j,b,hb,rfl⟩ := inert_single (Support.thetaSystem n) hu
    obtain ⟨i,_,c⟩ := back (asSec e) j
    obtain ⟨v,hv,r⟩ := ih (p.inner i j c) ⟨_,sec_inner e c⟩ b ha hb
    exact ⟨edge i v,edge_inert hv,(edge_comp ⟨s,e⟩ c v).trans
      (congrArg (edge (X := y) j) r)⟩

end Quotients
end
end WeakUnits.Theta.Dimension
