module
public import Geometry.SegalHomotopyGroups

@[expose] public section

/-! # Cancellation of simplicial homotopies along a one-sided inverse -/

namespace WeakUnits.Geometry.Large
open CategoryTheory Opposite Tamsamani Rezk.Kan
noncomputable section
variable {A B C D : Space.{1} 0}
variable {f g : nerve A ⟶ nerve B}

theorem path_pre (h : Path f g) (p : nerve C ⟶ nerve A) : Path (p ≫ f) (p ≫ g) :=
  path ((homotopic (f := back f) (g := back g) h).pre (back p))

theorem path_post (h : Path f g) (p : nerve B ⟶ nerve C) : Path (f ≫ p) (g ≫ p) :=
  path ((homotopic (f := back f) (g := back g) h).post (back p))

theorem retract_homotopy (d : IsHomotopyEquivalence f) {s : nerve B ⟶ nerve A}
    (h : f ≫ s = 𝟙 _) : Path (𝟙 _) (s ≫ f) := by
  obtain ⟨t,_,r⟩ := d
  have u := path_post (C := A) r s
  rw [Category.id_comp,Category.assoc,h,Category.comp_id] at u
  exact .trans _ _ _ r (.symm _ _ (path_post (C := B) u f))

theorem cancel_on_source (d : IsHomotopyEquivalence f)
    {p q : nerve B ⟶ nerve C} (h : Path (f ≫ p) (f ≫ q)) : Path p q := by
  obtain ⟨s,_,r⟩ := d
  have u := path_post (C := C) r p
  have v := path_post (C := C) r q
  rw [Category.id_comp,Category.assoc] at u v
  exact .trans _ _ _ u (.trans _ _ _ (path_pre (C := B) h s) (.symm _ _ v))

theorem detect_composite {p : nerve B ⟶ nerve C}
    (a : IsHomotopyEquivalence f) (b : IsHomotopyEquivalence p) :
    Bisimplicial.SegalFibre.Detected (f ≫ p) :=
  Bisimplicial.SegalFibre.detect
    (((homotopy_equivalence (f := back f)).mpr a).comp ((homotopy_equivalence (f := back p)).mpr b))

end
end WeakUnits.Geometry.Large
