module
public import WeakUnits.LoweredCofaces

@[expose] public section

/-! # The deleted globe loses one dimension and its two sides get the same image -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {i : (theta n).hom g x} {p : (theta n).hom x y} (d : Removes i p)

include d in
theorem remains (f : (theta n).hom z x) (hz : (Support.thetaSystem n).globe z)
    (hf : (Support.thetaSystem n).inert f) (ne : ¬ (z = g ∧ HEq f i)) :
    (Support.thetaSystem n).inert ((theta n).mul f p) := by
  rcases dichotomy _ d.split f hz hf with k|k
  · exact k
  exact (ne (d.only f hz hf k)).elim

include d in
theorem is_terminal_generator (hg : (Support.thetaSystem n).globe g)
    (hi : (Support.thetaSystem n).inert i) : Maximal i := by
  intro t j ht hj f e
  have k : Lowered (yo y) ((yo y).res i p) := d.lost
  obtain ⟨rfl,_⟩ := d.only j ht hj (coface (representable y) hg hi k j ht hj f e)
  exact Nat.le_refl _

theorem face_degree {a : X.obj g} (hg : (Support.thetaSystem n).globe g)
    (f : (theta n).hom z g) : degree X (X.res f a) ≤ degree X a := by
  obtain ⟨h,q,b,_,_,r⟩ := through_globe a hg
  have e : X.res ((theta n).mul f q) b = X.res f a := by rw [← X.comp,r]
  exact Nat.le_trans (min_size _ _ (disk_globe _ _) b e) (Nat.le_of_eq (disk_size _ _ h))

include d in
theorem rank_of_image (hg : (Support.thetaSystem n).globe g)
    (hi : (Support.thetaSystem n).inert i) :
    degree (yo y) ((theta n).mul i p) + 1 = (Support.thetaSystem n).size g := by
  have k := d.lost
  unfold Lowered at k
  obtain ⟨w,q,s,l,r,_⟩ := disk_drop hg (Nat.lt_of_le_of_lt (Nat.zero_le _) k)
  have v := remains d ((theta n).mul s i) ((Support.thetaSystem n).subglobe r hg)
    ((Support.thetaSystem n).inert_mul r hi) (fun e => by have := congrArg (Support.thetaSystem n).size e.1; omega)
  have e := (exact_iff _).mpr (inert_nd v)
  rw [(theta n).assoc] at e
  have t := face_degree (X := yo y) (a := (theta n).mul i p) hg s
  change degree (yo y) ((theta n).mul s ((theta n).mul i p)) ≤ _ at t
  omega

include d in
theorem identify (hg : (Support.thetaSystem n).globe g)
    (q : (theta n).hom g z) (f f' : (theta n).hom z g)
    (l : (Support.thetaSystem n).size g = (Support.thetaSystem n).size z + 1)
    (a : (theta n).mul f q = (theta n).unit z) (b : (theta n).mul f' q = (theta n).unit z) :
    (theta n).mul f ((theta n).mul i p) = (theta n).mul f' ((theta n).mul i p) := by
  obtain ⟨u,e⟩ := collapse_test d.lost hg (d := q) ⟨f,a⟩ l
  change (theta n).hom z y at u
  change (theta n).mul q u = (theta n).mul i p at e
  rw [← e,← (theta n).assoc,← (theta n).assoc,a,b]

end Quotients
end
end WeakUnits.Theta.Dimension
