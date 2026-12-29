module
public import Geometry.InternalCellColimit

@[expose] public section

/-! # Equivalence of cellwise freeness and the strict multispan colimit -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories Opposite
open Theta Theta.Site StrictTower Sites.CollapseQuotient
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ}

namespace Disks
open StrictTower.Globes
variable {A B : StrictCat n} {k : ℕ} {I : Type}

variable (b : I → Bool → (sections n k).obj A) (f : A ⟶ B)
    (t : I → (sections n (k+1)).obj B)

theorem names {X Y : StrictCat n} (s : (sections n k).obj X) (q : X ⟶ Y)
    (f : disk n k ⟶ Y) : (evaluated X).symm s ≫ q = f ↔
      (sections n k).map q s = evaluated Y f := by
  have e : evaluated Y ((evaluated (k := k) X).symm s ≫ q) = (sections n k).map q s :=
    ((globular n k).post ((globular n k).name s) q).trans
      (congrArg ((cells n k).map q) ((globular n k).read_name _))
  exact ⟨fun h => e.symm.trans (congrArg (evaluated Y) h),
    fun h => (evaluated Y).injective (e.trans h)⟩

theorem determines (E : Multicofork (attachment b)) :
    ∀ i e, (bound n k e).app E.pt (evaluated E.pt (E.π (some i))) =
      (sections n k).map (E.π none) (b i e) := by
  intro i e
  exact (side_read n k e (E.π (some i))).symm.trans
    ((names (b i e) (E.π none) (inclusion n k e ≫ E.π (some i))).mp (E.condition (i,e)).symm).symm

variable (w : ∀ i e, (bound n k e).app B (t i) = (sections n k).map f (b i e))

theorem colimit_property : Generated (n := n) (A := A.val) (B := B.val) k f t b ↔
    Nonempty (IsColimit (attached b f t w)) := by
  rw [extension]
  constructor
  · intro h
    have q (E : Multicofork (attachment b)) := h.2 E.pt (E.π none)
      (fun i => evaluated E.pt (E.π (some i))) (determines b E)
    refine ⟨Multicofork.IsColimit.mk _ (fun E => (q E).choose) ?_ ?_⟩
    · rintro E (_ | i)
      · exact (q E).choose_spec.1.1
      exact (names (t i) _ _).mpr ((q E).choose_spec.1.2 i)
    intro E m r
    exact (q E).choose_spec.2 m ⟨r none,fun i => (names (t i) m _).mp (r (some i))⟩
  rintro ⟨u⟩
  refine ⟨w,?_⟩
  intro D p s j
  let L := attached b p s j
  have e (i : Option I) : (attached b f t w).π i ≫ u.desc L = L.π i :=
    u.fac L (WalkingMultispan.right i)
  refine ⟨u.desc L,⟨e none,fun i => ?_⟩,?_⟩
  · exact ((names (t i) (u.desc L) ((evaluated D).symm (s i))).mp (e (some i))).trans
      ((evaluated D).apply_symm_apply _)
  rintro m ⟨a,c⟩
  apply Multicofork.IsColimit.hom_ext u
  rintro (_ | i)
  · exact a.trans (e none).symm
  exact ((names (t i) m ((evaluated D).symm (s i))).mpr
    ((c i).trans ((evaluated D).apply_symm_apply _).symm)).trans (e (some i)).symm

end Disks
end
end WeakUnits.Geometry.Unital
