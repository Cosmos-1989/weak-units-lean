module
public import WeakUnits.PureBinaryPorts
public import WeakUnits.GeneratorPaths

@[expose] public section

/-! # Relative path classes at a binary input or output globe -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Binary
variable {a b : (siteCat n).Obj} (i : Fin n)
variable {Y : Pre (siteCat n)} {m : Nat}

open Pasting.Arc (atEnd Joins Rel)

abbrev basePart := (bound n).sk (pos i)
abbrev rimPart := (bound n).sk (peak n)
abbrev down (Y : Pre (siteCat n)) := evaluate Y (basePart i)
abbrev border (Y : Pre (siteCat n)) := evaluate Y (rimPart (n := n))

def along (Y : Pre (siteCat n)) (s : (siteCat n).hom (peak n) (pos i)) :
    Map (space (basePart i) Y) (space (rimPart (n := n)) Y) where
  app t := {
    val f h := t.val ((siteCat n).mul f s) ((skeleton _ (real i)).mpr
      ((skeleton f (peak_real _)).mp h))
    natural f g h := (t.congr _ _ ((siteCat n).assoc f g s)).trans (t.natural f _
      ((skeleton _ (real i)).mpr ((skeleton g (peak_real _)).mp h))) }
  natural _ _ := rfl

theorem face_square (s : (siteCat n).hom (peak n) (pos i)) (v : (Y.obj (pos i)).obj m) :
    (border (n := n) Y).app ((Y.act s).app v) = (along i Y s).app ((down i Y).app v) :=
  Site.Label.ext fun f _ => Y.comp f s v

variable (g : (space (basePart i) Y).obj 1) (v w : (Y.obj (pos i)).obj 0)
abbrev compares (s : (siteCat n).hom (peak n) (pos i)) :=
  Joins (border (n := n) Y) ((along i Y s).app g) ((Y.act s).app v) ((Y.act s).app w)

theorem compares_iff (s : (siteCat n).hom (peak n) (pos i)) :
    compares i g v w s ↔ Matched (Globes.pair v w) g s := by
  constructor
  · rintro ⟨u,l,r,m⟩
    refine ⟨u,?_,fun f k => Site.Label.at_eq m f ((bound n).source _ k)⟩
    intro j
    have b : j = 0 ∨ j = 1 := by omega
    rcases b with rfl|rfl
    · exact l
    exact r
  rintro ⟨u,l,r⟩
  exact ⟨u,l 0,l 1,Site.Label.ext fun f k => r f ((skeleton f (peak_real _)).mp k)⟩

end Binary

end
end WeakUnits.Theta.Positive.PureSite
