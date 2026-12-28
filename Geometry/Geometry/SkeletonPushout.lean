module
public import Geometry.PastingEquivalences

@[expose] public section

/-! # The generating cells and the canonical map out of any skeleton pushout -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Theta.Positive
namespace PastingStep
variable {n : ℕ} {U V : Full (theta n)}

open Theta.NerveStep
variable {I : Type} {A B : SetPre (theta n)} {z : (theta n).Obj} (s : NerveStep A B I z)

abbrev boundary (I : Type) (z : (theta n).Obj) := transform (rims I z).const
abbrev attach := transform s.walls.const
abbrev cells := transform s.globes.const
abbrev lower := transform s.base.const
abbrev includeOld := transform s.inc.const
abbrev compare := transform s.comparison.const
abbrev labels := cells s ≫ compare s
abbrev disks (I : Type) (z : (theta n).Obj) := simplicial (copies I (yo z)).const

theorem square : IsPushout (boundary I z) (attach s) (cells s) (lower s) :=
  pushout_of_read s.pushout_presheaf

theorem old : lower s ≫ compare s = includeOld s := read_injective s.lower_map

theorem matchFaces : boundary I z ≫ labels s = attach s ≫ includeOld s := by
  unfold labels
  rw [← Category.assoc,(square s).w,Category.assoc,old]

theorem onCell (t : I) :
    transform (summand t (yo z)).const ≫ labels s = transform (s.attachment.atCell t).const :=
  read_injective (s.generator_map t)

variable {i : disks I z ⟶ U} {j : simplicial A.const ⟶ U}

theorem arbitrary (w : IsPushout (boundary I z) (attach s) i j)
    {f : U ⟶ simplicial B.const} (e : i ≫ f = labels s) (r : j ≫ f = includeOld s) :
    Tested f := by
  apply tested
  obtain ⟨g,_,_,unique,hg⟩ := s.comparison_of_pushout (read_pushout w)
  rw [unique (readMap f) (congrArg readMap e) (congrArg readMap r)]
  exact hg

theorem byDescent (w : IsPushout (boundary I z) (attach s) i j) :
    Tested (w.desc (labels s) (includeOld s) (matchFaces s)) :=
  arbitrary s w (w.inl_desc _ _ _) (w.inr_desc _ _ _)

theorem onSubobject : Tested (compare s) :=
  arbitrary s (square s) rfl (old s)

theorem generator (w : IsPushout (boundary I z) (attach s) i j) (t : I) :
    (transform (summand t (yo z)).const ≫ i) ≫ w.desc (labels s) (includeOld s) (matchFaces s) =
      transform (s.attachment.atCell t).const := by
  rw [Category.assoc,w.inl_desc,onCell]

end PastingStep
end
end WeakUnits.Geometry.Sites
