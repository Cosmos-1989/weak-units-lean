module
public import WeakUnits.OldLifting

@[expose] public section

/-! # Unique lifting through the interior of a generating disk -/
namespace WeakUnits.Theta
open Site
namespace NerveStep
open Collapse Expansion
variable {n : Nat} {L H L' H' : SetPre (theta n)} {J J' : Type}
    {s : NerveStep L H J (topGlobe n).obj} {s' : NerveStep L' H' J' (topGlobe n).obj}
    {f : NatMap H H'} {l : NatMap L L'} {j : J → J'}
    {x y : (theta n).Obj} {r : H.obj (topGlobe n).obj}

theorem cell_injective (s : NerveStep L H J (topGlobe n).obj) (i k : J)
    (v w : (yo (topGlobe n).obj).obj x) (out : ¬ s.old.has ((s.attachment.atCell i).app v))
    (e : (s.attachment.atCell i).app v = (s.attachment.atCell k).app w) :
    i = k ∧ v = w := by
  have q := s.attachment.separate i k v w
    (fun b => out ((s.attachment.boundary _ _).mpr b))
    (fun b => out (e.symm ▸ (s.attachment.boundary _ _).mpr b)) e
  exact ⟨(Sigma.mk.inj q).1,eq_of_heq (Sigma.mk.inj q).2⟩

theorem cell_factor (s : NerveStep L H J (topGlobe n).obj) (W : Weights s.domain)
    (i : J) (v : (yo (topGlobe n).obj).obj x) (out : ¬ s.old.has ((s.attachment.atCell i).app v))
    {g : (theta n).hom x y} (a : (Support.thetaSystem n).active g)
    (b : H.obj y) (e : H.res g b = (s.attachment.atCell i).app v) :
    ∃ w : (yo (topGlobe n).obj).obj y,
      (yo _).res g w = v ∧ (s.attachment.atCell i).app w = b := by
  have d := W.detect b (by
    rw [← total_active (X := H) b a,e]
    exact s.domain.stable _ (s.attachment.land _ _))
  obtain ⟨k,w,rfl⟩ := s.attachment.cover b d (fun h => out (e ▸ s.old.stable _ h))
  obtain ⟨rfl,h⟩ := s.cell_injective i k _ _ out
    (e.symm.trans ((s.attachment.atCell k).natural g w).symm)
  exact ⟨w,h.symm,rfl⟩

theorem Subst.cartesian_cell (a : s.Subst s' l j f)
    (W : Weights s.domain) (V : Weights s'.domain) {t : H.obj x} (e : s.domain.has t)
    (out : ¬ s.old.has t) : Cartesian (Support.thetaSystem n) f t := by
  obtain ⟨i,v,rfl⟩ := s.attachment.cover _ e out
  intro y g h b u
  have r := u.trans (a.cell i v)
  have k : ¬ s'.old.has ((s'.attachment.atCell (j i)).app v) :=
    fun m => out (a.reflect_old e ((a.cell _ _).symm ▸ m))
  obtain ⟨w,c,m⟩ := s'.cell_factor V _ _ k h b r
  refine ⟨(s.attachment.atCell i).app w,⟨((s.attachment.atCell i).natural g w).symm.trans
    (congrArg _ c),(a.cell i w).trans m⟩,?_⟩
  intro t d
  obtain ⟨z,_,q⟩ := s.cell_factor W _ _ out h t d.1
  have z₁ : ¬ s'.old.has ((s'.attachment.atCell (j i)).app w) := by
    intro l
    exact k (r ▸ s'.old.stable g (m ▸ l))
  have z₂ := (s'.cell_injective (j i) (j i) w z z₁ ((m.trans d.2.symm).trans
    ((congrArg _ q.symm).trans (a.cell _ _)))).2
  exact q.symm.trans (congrArg _ z₂.symm)
end NerveStep
end WeakUnits.Theta
