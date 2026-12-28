module
public import Geometry.SkeletonLabelling

@[expose] public section

/-! # The fixed-boundary pullback functor on the comma category of lower labellings -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

abbrev restrictAlong (i : Theta.Fun D C) : Full C ⥤ Full D :=
  (Functor.whiskeringLeft _ _ _).obj (res i)

abbrev Label (i : Theta.Fun D C) := Comma (𝟭 (Full D)) (restrictAlong i)

namespace Label
variable {i : Theta.Fun D C} {P Q R : Label i}

abbrev apex (P : Label i) :=
  Limits.pullback (unit i P.right) ((ran i).map P.hom)

abbrev ambient (P : Label i) : apex P ⟶ P.right :=
  Limits.pullback.fst _ _

abbrev boundary (P : Label i) : apex P ⟶ (ran i).obj P.left :=
  Limits.pullback.snd _ _

theorem square (P : Label i) :
    IsPullback (ambient P) (boundary P) (unit i P.right) ((ran i).map P.hom) :=
  IsPullback.of_hasPullback _ _

theorem compatible (w : P ⟶ Q) : (ambient P ≫ w.right) ≫ unit i Q.right =
    (boundary P ≫ (ran i).map w.left) ≫ (ran i).map Q.hom := by
  have l : unit i P.right ≫ (ran i).map ((restrictAlong i).map w.right) =
      w.right ≫ unit i Q.right := ((res i).ranAdjunction SSet.{0}).unit.naturality w.right |>.symm
  have r : w.left ≫ Q.hom = P.hom ≫ (restrictAlong i).map w.right := w.w
  rw [Category.assoc,← l,← Category.assoc,(square P).w,Category.assoc,
    ← Functor.map_comp,← r,Functor.map_comp,Category.assoc]

def change (w : P ⟶ Q) : apex P ⟶ apex Q :=
  Limits.pullback.lift _ _ (compatible w)

@[reassoc] theorem change_ambient (w : P ⟶ Q) : change w ≫ ambient Q = ambient P ≫ w.right :=
  Limits.pullback.lift_fst _ _ _

@[reassoc] theorem change_boundary (w : P ⟶ Q) :
    change w ≫ boundary Q = boundary P ≫ (ran i).map w.left :=
  Limits.pullback.lift_snd _ _ _

def bundle (i : Theta.Fun D C) : Label i ⥤ Full C where
  obj := apex
  map := change
  map_id P := by
    apply (square P).hom_ext
    · rw [change_ambient,Category.id_comp]
      exact Category.comp_id _
    · rw [change_boundary,Category.id_comp]
      change boundary P ≫ (ran i).map (𝟙 _) = _
      rw [(ran i).map_id,Category.comp_id]
  map_comp {P Q R} w v := by
    apply (square R).hom_ext
    · rw [change_ambient,Category.assoc,change_ambient,change_ambient_assoc]
      rfl
    · rw [change_boundary,Category.assoc,change_boundary,change_boundary_assoc]
      exact congrArg (fun a => boundary P ≫ a) ((ran i).map_comp w.left v.left)

end Label

end
end WeakUnits.Geometry.Sites.Skeleton
