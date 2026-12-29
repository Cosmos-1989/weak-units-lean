module
public import WeakUnits.MaximalGenerator

@[expose] public section

/-! # Erasing a terminal slot lowers precisely its generating edge -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {U V : Shape (theta n)} {i k : Fin U.len} {j : Fin V.len}

theorem point_survives {x y : (theta n).Obj} (p : (theta n).hom x y)
    (f : (theta n).hom (theta n).pt x) :
    ¬ Lowered (yo y) ((theta n).mul f p) :=
  fun l => (lowered_iff _).mp l (inert_nd (point_inert _))

theorem shortened_inner (i : Fin U.len) {j}
    (h : Cross (shorten U i).outer k j) :
    (Support.thetaSystem n).inert ((shorten U i).inner k j h) := by
  obtain rfl := same_slot (live i j).2 h
  exact (Support.thetaSystem n).inert_id _

theorem inner_lost {p : Hom U V} (hp : Split (C := wreath (theta n)) p)
    (h : Cross p.outer k j)
    {f : (theta n).hom g (U.slot k)} (hg : (Support.thetaSystem n).globe g)
    (hf : (Support.thetaSystem n).inert f)
    (l : Lowered (n := n+1) (yo V) (mul (edge k f) p)) :
    Lowered (yo (V.slot j)) ((theta n).mul f (p.inner k j h)) := by
  rw [edge_comp hp h f] at l
  obtain ⟨s,e⟩ := hp
  rcases dichotomy (p.inner k j h) ⟨_,sec_inner e h⟩ f hg hf with u|u
  · exact ((lowered_iff _).mp l (inert_nd (n := n+1) (edge_inert u))).elim
  exact u

theorem killed_slot {m : Nat} {i k : Fin m} : Joint (erase i) k ↔ k = i := by
  simp only [Joint,erase,Fin.ext_iff]
  split <;> split <;> omega

theorem remove_terminal (i : Fin U.len)
    (e : (Support.thetaSystem n).size (U.slot i) = 0)
    {f : (theta n).hom g (U.slot i)} (hf : (Support.thetaSystem n).inert f) :
    Removes (n := n+1) (edge i f) (shorten U i) := by
  have h := split_shorten (thetaClosed n) U i
  refine ⟨.outer U i e,h,erase_size i e,lost_edge ((killed_slot).mpr rfl) f,?_⟩
  intro t a ht ha l
  rcases globe_cases t ht with rfl|⟨b,hb,rfl⟩
  · exact (point_survives (n := n+1) (shorten U i) a l).elim
  obtain ⟨k,r,hr,rfl⟩ := inert_single (Support.thetaSystem n) ha
  have eq : k = i := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,c⟩ := crosses (f := (erase i)) (i := k) (mt killed_slot.mp ne)
    have d := inner_lost h c hb hr l
    exact (lowered_iff _).mp d (inert_nd
      ((Support.thetaSystem n).inert_mul hr (shortened_inner i c)))
  subst k
  have eqg := (Support.thetaSystem n).le hf
  have eqb := (Support.thetaSystem n).le hr
  obtain ⟨q,v⟩ := (Support.thetaSystem n).rigid hf (by omega)
  obtain ⟨u,w⟩ := (Support.thetaSystem n).rigid hr (by omega)
  obtain rfl : b = g := u.trans q.symm
  rw [eq_of_heq (w.trans v.symm)]
  exact ⟨rfl,HEq.rfl⟩

end Quotients
end
end WeakUnits.Theta.Dimension
