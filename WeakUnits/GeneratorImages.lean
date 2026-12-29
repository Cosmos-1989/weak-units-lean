module
public import WeakUnits.GeneratorDegeneracy

@[expose] public section

/-! # Live and collapsed generators under a split epimorphism -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

theorem crosses {k l : Nat} {f : Arrow k l} {i : Fin k} (h : ¬ Joint f i) :
    ∃ j : Fin l, Cross f i j := by
  have b := f.bound (i.val+1) i.isLt
  have u := f.mono _ _ (Nat.le_of_lt i.isLt) i.isLt (Nat.le_succ i.val)
  have r := Nat.lt_of_le_of_ne u h
  exact ⟨⟨_,Nat.lt_of_lt_of_le r b⟩,Nat.le_refl _,r⟩

theorem lost_edge {U V : Shape (theta n)} {a : (theta n).Obj}
    {p : Hom U V} {i : Fin U.len} (h : Joint p.outer i)
    (f : (theta n).hom a (U.slot i)) :
    Lowered (yo (C := theta (n+1)) V) (g := susp a) (mul (edge i f) p) := by
  rw [constant_edge _ _ h]
  have v : Split ((theta (n+1)).last (susp a)) :=
    ⟨source a,((theta (n+1)).unique _).trans ((theta (n+1)).unique _).symm⟩
  have l : (Support.thetaSystem (n+1)).size (theta (n+1)).pt <
      (Support.thetaSystem (n+1)).size (susp a) := by
    rw [suspended_size]
    exact Nat.zero_lt_succ _
  exact drop (n := n+1) (X := yo V) v l _

theorem dichotomy (p : (theta n).hom x y) (hp : Split p)
    (i : (theta n).hom g x) (hg : (Support.thetaSystem n).globe g)
    (hi : (Support.thetaSystem n).inert i) :
    (Support.thetaSystem n).inert ((theta n).mul i p) ∨
      Lowered (yo y) ((theta n).mul i p) := by
  induction n with
  | zero => exact Or.inl trivial
  | succ n ih =>
    change Shape (theta n) at x y g
    change Hom x y at p
    change Hom g x at i
    rcases globe_cases g hg with rfl|⟨a,ha,rfl⟩
    · left
      change (Support.thetaSystem (n+1)).inert (mul i p)
      rw [point_repr (mul i p)]
      exact vertex_inert _ _ _
    obtain ⟨k,f,hf,rfl⟩ := inert_single (Support.thetaSystem n) hi
    by_cases e : Joint p.outer k
    · exact Or.inr (lost_edge e f)
    obtain ⟨j,c⟩ := crosses e
    have eq := edge_comp hp c f
    change (Support.thetaSystem (n+1)).inert (mul (edge k f) p) ∨
      Lowered (n := n+1) (yo y) (mul (edge k f) p)
    rw [eq]
    obtain ⟨s,v⟩ := hp
    rcases ih (p.inner k j c) ⟨_,sec_inner v c⟩ f ha hf with u|u
    · exact Or.inl (edge_inert u)
    right
    obtain ⟨b,d,r,l,hr,m⟩ := decompose (S := Support.thetaSystem n)
      (X := yo (y.slot j)) ((theta n).mul f (p.inner k j c))
    unfold Lowered at u
    rw [reduced l hr m] at u
    change (theta n).mul d r = _ at m
    change (theta n).hom b (y.slot j) at r
    rw [← m,← up_edge (X := y) d j r]
    obtain ⟨t,e⟩ := l
    exact drop (n := n+1) (X := yo y) (d := up d)
      ⟨up t,(up_mul t d).trans ((congrArg up e).trans (up_unit _))⟩
      (by rw [suspended_size,suspended_size]; omega) (edge j r)

end Quotients
end
end WeakUnits.Theta.Dimension
