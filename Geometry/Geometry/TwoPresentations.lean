module
public import Geometry.DefinitionSevenCorollary

@[expose] public section

/-! # Comparing two presentations of a full subcategory by natural weak changes -/
namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun Zigzag)
open Joyal.Marked (IsLocalization)
open SimplicialHo (Related)
variable {C D E : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
variable {R : RelFun C E} {S : RelFun D E} {P : Base E → Prop}
/-- Two strict triangles of weak changes on the original nerves suffice.
The localization of the ambient category is arbitrary. -/
theorem common_from_changes (r : FullPresentation R P) (s : FullPresentation S P)
    (v : Zigzag R (F.follow S)) (w : Zigzag S (G.follow R))
    {Y : SSet.{1}} {j : original E ⟶ Y} (h : IsLocalization (marked E) j) :
    ∃ (c : original C ⟶ targetOf j P) (t : original D ⟶ targetOf j P),
      c ≫ forgetProperty j P = originalMap R ≫ j ∧
      t ≫ forgetProperty j P = originalMap S ≫ j ∧ OverTarget F G c t := by
  obtain ⟨c,⟨a,l⟩,_⟩ := r.localizes h
  obtain ⟨t,⟨b,k⟩,_⟩ := s.localizes h
  refine ⟨c,t,l,k,⟨a,b,?_,?_⟩⟩
  · apply Joyal.Image.full_related (P := RepresentsProperty j P)
    change Related (c ≫ forgetProperty j P) ((originalMap F ≫ t) ≫ forgetProperty j P)
    rw [l,Category.assoc,k]
    exact Changes.under h v
  apply Joyal.Image.full_related (P := RepresentsProperty j P)
  change Related (t ≫ forgetProperty j P) ((originalMap G ≫ c) ≫ forgetProperty j P)
  rw [k,Category.assoc,l]
  exact Changes.under h w

end
end WeakUnits.Geometry.Localization
