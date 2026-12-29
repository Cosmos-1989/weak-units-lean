module
public import Geometry.BinaryRegionEquality
public import Mathlib.CategoryTheory.Limits.Yoneda

@[expose] public section

/-! # Yoneda identifies the overlap of the input images with the common globe -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

open Theta.Collapse PureSite
variable {n : ℕ}

variable {i : Fin n} {X Y : Pos (arrows n)} {a b : summit n ⟶ X}

open CategoryTheory (yoneda)

theorem meet (h : IsPushout (leg i true) (leg i false) a b) :
    IsPullback (leg i true) (leg i false) a b := by
  obtain ⟨x,t⟩ := rigid (comparison h)
  subst X
  obtain ⟨u,v⟩ := compare_ports h
  rw [eq_of_heq t,Category.comp_id] at u v
  rw [u,v]
  exact (pure_square i).toIsPullback

theorem yoneda_overlap (h : IsPushout (leg i true) (leg i false) a b) :
    IsPullback (yoneda.map (leg i true)) (yoneda.map (leg i false))
      (yoneda.map a) (yoneda.map b) :=
  yoneda.map_isPullback (meet h)

theorem overlap_eq (h : IsPushout (leg i true) (leg i false) a b) :
    Subfunctor.range (yoneda.map a) ⊓ Subfunctor.range (yoneda.map b) =
      Subfunctor.range (yoneda.map (leg i true ≫ a)) := by
  refine Subfunctor.ext (funext fun y => Set.ext fun f => ?_)
  constructor
  · rintro ⟨⟨v,rfl⟩,⟨w,t⟩⟩
    have s : v ≫ a = w ≫ b := t.symm
    exact ⟨(meet h).lift v w s,(Category.assoc _ _ _).symm.trans
      (congrArg (fun z => z ≫ a) ((meet h).lift_fst v w s))⟩
  rintro ⟨u,rfl⟩
  exact ⟨⟨u ≫ leg i true,Category.assoc u (leg i true) a⟩,
    ⟨u ≫ leg i false,(Category.assoc u (leg i false) b).trans (congrArg (u ≫ ·) h.w.symm)⟩⟩

end Gluing
end
end WeakUnits.Geometry.Sites
