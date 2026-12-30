module
public import WeakUnits.RectangularCoordinates

@[expose] public section

/-! # The two incidence indices on the positive and pure sites -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
open Pasting (HEquiv KanObject)
noncomputable section
variable {n : Nat}
namespace Grid
variable {G : Grid n}
theorem Faces.unique (A B : Faces G) : A = B := by
  have h : A.maps = B.maps := by
    have t : @A.maps.has = @B.maps.has := by
      funext x y f
      exact propext ((A.intervals f).trans (B.intervals f).symm)
    generalize A.maps = I at t ⊢
    generalize B.maps = J at t ⊢
    cases I
    cases J
    dsimp at t
    cases t
    rfl
  have c := funext (fun x => propext ((A.objects x).trans (B.objects x).symm))
  cases A with
  | mk I _ _ S a =>
    cases B with
    | mk J _ _ T b =>
      change I = J at h
      subst J
      cases S
      cases T
      dsimp at c
      cases c
      rfl

theorem includes (n : Nat) : Nonempty (standard n).Faces := by
  rw [standard_eq]
  exact ⟨canonical n⟩

namespace Faces
variable (A : Faces G)

def allFaces : Index A.maps G.ambient where
  obj x := x
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := A.inc h

def pureFaces : Index (trees n A.maps).arrows (trees n G.ambient).arrows where
  obj x := x
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := A.inc h

def pureBalls : Index A.balls.arrows (trees n A.maps).arrows :=
  (trees n A.maps).narrow A.balls.root (fun x => A.disks _ x.property)

def pureRows : Index G.axes (trees n G.ambient).arrows :=
  (trees n G.ambient).narrow G.row A.rows

end Faces
end Grid

end
end WeakUnits.Theta.Positive.PureSite.Direct
