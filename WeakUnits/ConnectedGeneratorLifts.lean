module
public import WeakUnits.SideRelations

@[expose] public section

/-! # Lifts of one surviving generator are connected by the side relations -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {A : Type}

section
variable {U V : Shape (theta n)} {p : Hom U V} {F : Hom (pt (theta n)) U → A}

theorem walk (h : Sides (n := n+1) p F) {i j : Nat} (hi : i ≤ U.len) (hj : j ≤ U.len)
    (le : i ≤ j) (e : p.outer.atV i hi = p.outer.atV j hj) :
    F (Strings.vertex U i hi) = F (Strings.vertex U j hj) := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · rfl
    have l := Nat.le_of_lt_succ lt
    have hj' : j ≤ U.len := Nat.le_of_lt hj
    have m := p.outer.mono _ _ hi hj' l
    have b := p.outer.mono _ _ hj' hj (Nat.le_succ j)
    have c : Joint p.outer ⟨j,hj⟩ := Nat.le_antisymm b (e.symm ▸ m)
    exact (ih hj' l (e.trans c.symm)).trans (adjacent h c)

theorem points (h : Sides (n := n+1) p F) (u v : Hom (pt (theta n)) U)
    (e : mul u p = mul v p) : F u = F v := by
  have k : p.outer.atV u.outer.first (u.outer.bound _ _) =
      p.outer.atV v.outer.first (v.outer.bound _ _) :=
    congrArg (fun a => (Hom.outer a).first) e
  rw [point_repr u,point_repr v]
  rcases Nat.le_total u.outer.first v.outer.first with l|l
  · exact walk h _ _ l k
  exact (walk h _ _ l k.symm).symm

end

theorem connected {p : (theta n).hom x y} (hp : Split p)
    (hg : (Support.thetaSystem n).globe g)
    {F : (theta n).hom g x → A} (h : Sides p F)
    (u v : (theta n).hom g x) (hu : (Support.thetaSystem n).inert u)
    (hv : (Support.thetaSystem n).inert v)
    (l : (Support.thetaSystem n).inert ((theta n).mul u p))
    (e : (theta n).mul u p = (theta n).mul v p) : F u = F v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Shape (theta n) at x y g
    change Hom x y at p
    change Hom g x at u v
    rcases globe_cases g hg with rfl|⟨a,ha,rfl⟩
    · exact points h u v e
    obtain ⟨i,b,k,rfl⟩ := inert_single (Support.thetaSystem n) hu
    obtain ⟨i',b',k',rfl⟩ := inert_single (Support.thetaSystem n) hv
    change mul (edge i b) p = mul (edge i' b') p at e
    obtain ⟨j,r⟩ := Support.Ordinal.covers l.1 (0 : Fin 1)
    have r' : Cross (mul (edge i' b') p).outer (0 : Fin 1) j := e ▸ r
    obtain ⟨k₁,w,c⟩ := split_cross (f := (edge i b).outer) (g := p.outer) r
    obtain ⟨k₂,w',c'⟩ := split_cross (f := (edge i' b').outer) (g := p.outer) r'
    obtain rfl := edge_unique i w
    obtain rfl := edge_unique i' w'
    obtain rfl := same_slot c c'
    have t := component (edge i b) p _ _ _ w c r
    have m := component (edge i b') p _ _ _ w' c' r'
    have u : (Support.thetaSystem n).inert ((theta n).mul b (p.inner i j c)) :=
      t ▸ l.2 _ _ r
    have f := (t.symm.trans (Support.Wreath.inner_eq e _ _ r r')).trans m
    obtain ⟨s,hs⟩ := hp
    exact ih (F := fun v => F (edge i v)) ⟨_,sec_inner hs c⟩ ha
      (along_slot ⟨s,hs⟩ c h) b b' k k' u f

end Quotients
end
end WeakUnits.Theta.Dimension
