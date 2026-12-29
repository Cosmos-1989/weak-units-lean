module
public import WeakUnits.DeletionUniqueness

@[expose] public section

/-! # The order of quotient maps is inclusion of the sets of lowered generators -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {p : (theta n).hom x y} {q : (theta n).hom x z}

theorem through (hp : Split p) :
    Respects (yo y) (yo z) p q ↔ ∃ f, (theta n).mul p f = q ∧
      ∀ g, (theta n).mul p g = q → g = f :=
  effective_quotient (a := q) hp (representable z)

theorem quotient_eq (hp : Split p) (hq : Split q)
    (l : Respects (yo y) (yo z) p q) (r : Respects (yo z) (yo y) q p) :
    y = z ∧ HEq p q := by
  obtain ⟨f,hf⟩ := recover hp l
  obtain ⟨g,hg⟩ := recover hq r
  have u : (theta n).mul f g = (theta n).unit y := by
    apply injective hp (yo y)
    exact (((theta n).assoc p f g).symm.trans
      ((congrArg (fun a => (theta n).mul a g) hf).trans hg)).trans ((theta n).right p).symm
  have v : (theta n).mul g f = (theta n).unit z := by
    apply injective hq (yo z)
    exact (((theta n).assoc q g f).symm.trans
      ((congrArg (fun a => (theta n).mul a f) hg).trans hf)).trans ((theta n).right q).symm
  have a : Split f := ⟨_,v⟩
  have b : Split g := ⟨_,u⟩
  obtain ⟨rfl,j⟩ := (thetaClosed n).rigid a
    (Nat.le_antisymm ((thetaClosed n).lower a) ((thetaClosed n).lower b))
  rw [eq_of_heq j,(theta n).right] at hf
  exact ⟨rfl,heq_of_eq hf⟩

/-- A maximal generator which survives has only one lift. -/
theorem unique_live {i j : (theta n).hom g x} (hp : Split p)
    (hg : (Support.thetaSystem n).globe g) (hi : (Support.thetaSystem n).inert i)
    (m : Maximal i) (hj : (Support.thetaSystem n).inert j)
    (l : (Support.thetaSystem n).inert ((theta n).mul i p))
    (e : (theta n).mul i p = (theta n).mul j p) : i = j := by
  classical
  let F := fun u : (theta n).hom g x => decide (i = u)
  have t : Sides p F := by
    intro b d a c f _ hb hf h _ _ _
    have no (v : (theta n).hom g b) : i ≠ (theta n).mul v f := by
      intro eq
      have := m f hb hf v eq.symm
      omega
    simp only [F, no, decide_false]
  exact of_decide_eq_true ((connected hp hg t i j hi hj l e).symm.trans (decide_eq_true rfl))

theorem still_maximal {i : (theta n).hom g x} (hp : Split p)
    (hg : (Support.thetaSystem n).globe g) (hi : (Support.thetaSystem n).inert i)
    (m : Maximal i) (l : (Support.thetaSystem n).inert ((theta n).mul i p)) :
    Maximal ((theta n).mul i p) := by
  intro t j ht hj a e
  have u := (Support.thetaSystem n).inert_cancel hj (e.symm ▸ l)
  obtain ⟨f,hf,rfl⟩ := lift_globe p hp j ht hj
  rw [← (theta n).assoc] at e
  exact m f ht hf a (unique_live hp hg hi m
    ((Support.thetaSystem n).inert_mul u hf) l e.symm).symm

end Quotients
end
end WeakUnits.Theta.Dimension
