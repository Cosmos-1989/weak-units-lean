module
public import WeakUnits.SaturatedSquare

@[expose] public section

/-! # Completeness expressed as homotopy equivalence onto a union of components -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace ComponentsOf
variable {S : Sub X} {T : Sub Y} {R : Sub B} {f : Map X Y}

theorem fibration (t : Closed S) (k : KanFibration f) : KanFibration (S.incl.thenMap f) := by
  intro K U V u w p q e
  obtain ⟨l,a,b⟩ := k u w (p.post S.incl) q e
  let j : Map V.toSimp X := ⟨fun x => l.val x.val x.property,fun v x => l.natural v x.val x.property⟩
  have z : ∀ {n} (x : V.toSimp.obj n), S.has (j.app x) := by
    apply detect (S := Boxes.within U V) w t
    intro n x h
    exact (congrArg S.has (val_eq a x.val h)).mpr (p.val x.val h).property
  exact ⟨⟨fun x h => ⟨_,z ⟨x,h⟩⟩,fun v x h => Subtype.ext (l.natural v x h)⟩,
    PartialMap.ext fun x h => Subtype.ext (val_eq a x h),b⟩

open Degeneracy (inject project)

theorem complete_iff {r : Map Y X} (s : ∀ {n} (t : X.obj n), r.app (f.app t) = t)
    (k : KanFibration r) :
    Vertical.Anodyne (inside f.range f.saturation) ↔ HEquiv (inject f) := by
  rw [Degeneracy.test_iff s k,project,KanFibration.trivial_iff (fibration (saturated f) k)]
  have h : HEquiv ((inject f).thenMap (project f r)) :=
    (congrArg HEquiv (show (inject f).thenMap (project f r) = identity X from Map.ext s)).mpr
      ⟨identity _,.refl _,.refl _⟩
  exact ⟨fun w => HEquiv.cancel_right w h,fun w => HEquiv.cancel_left w h⟩

end ComponentsOf
end WeakUnits.Pasting
