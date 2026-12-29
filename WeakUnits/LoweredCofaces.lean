module
public import WeakUnits.ElementaryDeletion

@[expose] public section

/-! # Cofaces of a lowered generator and descent by one chosen maximal generator -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {i : (theta n).hom g x} {a : X.obj x}

theorem coface (k : Effective X) (hg : (Support.thetaSystem n).globe g)
    (hi : (Support.thetaSystem n).inert i) (e : Lowered X (X.res i a))
    (j : (theta n).hom z x) (hz : (Support.thetaSystem n).globe z)
    (hj : (Support.thetaSystem n).inert j) (f : (theta n).hom g z)
    (u : (theta n).mul f j = i) : Lowered X (X.res j a) := by
  obtain ⟨w,p,b,hp,_,v,rfl,_⟩ := k.classification a
  have l := reflected p v i hg hi e
  rcases dichotomy p hp j hz hj with r|r
  · have h := (Support.thetaSystem n).inert_cancel hj (u.symm ▸ hi)
    have h' : (Support.thetaSystem n).inert ((theta n).mul i p) := by
      rw [← u,(theta n).assoc]
      exact (Support.thetaSystem n).inert_mul h r
    exact ((lowered_iff _).mp l (inert_nd h')).elim
  exact imposed p b j hz hj r

theorem ascend (k : Effective X) (hg : (Support.thetaSystem n).globe g)
    (hi : (Support.thetaSystem n).inert i) (e : Lowered X (X.res i a)) :
    ∃ (t : (theta n).Obj) (j : (theta n).hom t x),
      (Support.thetaSystem n).globe t ∧ (Support.thetaSystem n).inert j ∧ Maximal j ∧
      Lowered X (X.res j a) ∧ ∃ f, (theta n).mul f j = i := by
  induction d : (Support.thetaSystem n).size x - (Support.thetaSystem n).size g
      using Nat.strongRecOn generalizing g with
  | ind d ih =>
    by_cases m : Maximal i
    · exact ⟨g,i,hg,hi,m,e,_,(theta n).left _⟩
    unfold Maximal at m
    simp only [Classical.not_forall] at m
    obtain ⟨t,j,ht,hj,f,u,l⟩ := m
    have := (Support.thetaSystem n).le hj
    obtain ⟨v,r,hv,hr,m,w,b,s⟩ := ih
      ((Support.thetaSystem n).size x - (Support.thetaSystem n).size t) (by omega)
      ht hj (coface k hg hi e j ht hj f u) rfl
    exact ⟨v,r,hv,hr,m,w,(theta n).mul f b,by rw [(theta n).assoc,s,u]⟩

theorem maximal_loss (k : Effective X) (e : ¬ OnGenerators X a) :
    ∃ (g : (theta n).Obj) (i : (theta n).hom g x),
      (Support.thetaSystem n).globe g ∧ (Support.thetaSystem n).inert i ∧
      Maximal i ∧ Lowered X (X.res i a) := by
  unfold OnGenerators at e
  simp only [Classical.not_forall] at e
  obtain ⟨g,i,hg,hi,l⟩ := e
  have m : Lowered X (X.res i a) :=
    (lowered_iff _).mpr fun h => l ((exact_iff _).mpr h)
  obtain ⟨y,j,u,v,w,b,_⟩ := ascend k hg hi m
  exact ⟨y,j,u,v,w,b⟩

theorem exact_step {p : (theta n).hom x y} (d : Removes i p)
    (e : Lowered X (X.res i a)) : Respects (yo y) X p a := by
  intro t j ht hj l
  obtain ⟨rfl,k⟩ := d.only j ht hj l
  cases eq_of_heq k
  exact e

end Quotients
end
end WeakUnits.Theta.Dimension
