module
public import WeakUnits.RaisedJoins

@[expose] public section

/-! # Transporting relative change of labels across all subpresheaves -/
namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site
open Pasting.Arc (atEnd Joins)
open Domains (onPart)
variable {C D : Cat} {X : SetPre C} {Y : SetPre D} {V : Pre C} {T : Pre D}

/-- The assertion holds simultaneously for every intermediate domain,
with the original path fixed up to the generating subobject. -/
def Restores (S B : Part X) (a b a' b' : (space (full X) V).obj 0) : Prop :=
  ∀ (o : Below S B) {K : Part X} (i : Below B K) {g h : (space B V).obj 1},
    onPart B a = atEnd g 0 → onPart B b = atEnd g 1 →
    (select V o).app g = (select V o).app h →
    Joins (select V i) h (onPart K a') (onPart K b') →
    Joins (select V i) g (onPart K a) (onPart K b)

theorem Restores.push {S B : Part X} {a b a' b' : (space (full X) V).obj 0}
    (r : Restores S B a b a' b') (o : Below S B)
    (F : Domains X V Y T) (s : Function.Surjective F.part) :
    Restores (F.part S) (F.part B) (F.total.to.app a) (F.total.to.app b)
      (F.total.to.app a') (F.total.to.app b') := by
  intro _ K i g h e f same w
  obtain ⟨J,rfl⟩ := s K
  have j : Below B J := F.reflect i
  obtain ⟨g,rfl⟩ := (F.compare B).onto 1 g
  obtain ⟨h,rfl⟩ := (F.compare B).onto 1 h
  exact (F.joins j g a b).mpr (r o j ((F.at_end g a 0).mp e) ((F.at_end g b 1).mp f)
    ((F.old_path o).mp same) ((F.joins j h a' b').mp w))

end WeakUnits.Theta.Positive.PureSite.Extension
