module
public import Geometry.RecursiveCommonTheta

@[expose] public section

/-! # Comparison of two common localization targets respecting both original nerves -/
namespace WeakUnits.Geometry.Localization.OverTarget
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open SimplicialHo (Related Pair Categorical)
variable {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
    {X Y : SSet.{1}} {a : original C ⟶ X} {b : original D ⟶ X}
    {c : original C ⟶ Y} {d : original D ⟶ Y}
    (u : OverTarget F G a b) (v : OverTarget F G c d)
    {p : X ⟶ Y} {q : Y ⟶ X}
include u v

theorem simultaneous :
    Related (a ≫ p) c ↔ Related (b ≫ p) d := by
  let _ := v.left.target
  constructor
  · intro t
    have e := Joyal.related_post u.backward p
    rw [Category.assoc] at e
    exact e.trans ((Joyal.related_pre t (originalMap G)).trans v.backward.symm)
  intro t
  have e := Joyal.related_post u.forward p
  rw [Category.assoc] at e
  exact e.trans ((Joyal.related_pre t (originalMap F)).trans v.forward.symm)

theorem unique_up_to_equivalence {r : X ⟶ Y}
    (h : Related (a ≫ p) c) (k : Related (b ≫ r) d) :
    Related p r := by
  let _ := v.left.target
  exact u.left.uniqueness (h.trans ((u.simultaneous v).mpr k).symm)

theorem inverse_pair (l : Related (a ≫ p) c) (r : Related (d ≫ q) b) :
    Pair p q := by
  let _ := u.left.target
  let _ := v.left.target
  have s := (v.simultaneous u).mpr r
  have i := Joyal.related_post l q
  have j := Joyal.related_post s p
  rw [Category.assoc] at i j
  exact ⟨⟨u.left.uniqueness (by rw [Category.comp_id]; exact (i.trans s).symm),
    v.left.uniqueness (by rw [Category.comp_id]; exact (j.trans l).symm)⟩,u.left.target,v.left.target⟩

theorem compare :
    ∃ (r : X ⟶ Y) (s : Y ⟶ X), Pair r s ∧ Related (a ≫ r) c ∧ Related (b ≫ r) d ∧
      Related (c ≫ s) a ∧ Related (d ≫ s) b := by
  obtain ⟨r,_,l⟩ := target_equivalence u.left v.left
  obtain ⟨s,_,k⟩ := target_equivalence v.right u.right
  exact ⟨r,s,u.inverse_pair v l k,l,(u.simultaneous v).mp l,(v.simultaneous u).mpr k,k⟩

end
end WeakUnits.Geometry.Localization.OverTarget
