module
public import WeakUnits.LiveBinaryFace

@[expose] public section

/-! # A collapsed globe contributes the same lower face twice -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Binary
open Pasting.Arc (atEnd Joins Rel)
variable {i : Fin 2} {C : IndexShape} {X : Pre (theta 2)} {Y : Pre (siteCat 2)}
    {m : Nat} {a b : (siteCat 2).Obj}

namespace CollapseMap
variable (D : CollapseMap i C)

variable (s : (siteCat 2).hom (peak 2) (pos i))

abbrev twoDisk : Disks.Pair 2 := Disks.pair 2 1

abbrev endsOn (j) : (rimPart (n := 2)).has
    (x := Fold.small twoDisk) (Fold.face twoDisk j) :=
  (congrArg (fun d : Part (yo (peak 2)) =>
    d.has (x := Fold.small twoDisk) (Fold.face twoDisk j)) (top_boundary 2)).mpr
    (Fold.side twoDisk j)

def Dropped := ∃ a : (theta 2).hom twoDisk.low C.val,
  (theta 2).mul s.val D.arrow = (theta 2).mul twoDisk.down a

theorem dropped_start (k : D.Dropped s) (q : Presents X Y) (x : (X.obj C.val).obj m) :
    ∃ y, (Y.act s).app ((D.start q).app x) = (Fold.image twoDisk q).app (m := m) y := by
  obtain ⟨a,e⟩ := k
  refine ⟨(X.act a).app x,(D.maps_start s q x).trans ?_⟩
  exact congrArg (q.compare.val (peak 2)).app ((congrArg (fun f => (X.act f).app x) e).trans
    (X.comp twoDisk.down a x).symm)

theorem dropped_mask (k : D.Dropped s) (u : (Y.obj (place C)).obj m) :
    Fold.equalSides twoDisk endsOn ((D.slot s Y).app u) := by
  obtain ⟨a,e⟩ := k
  have eq (j) : (theta 2).mul ((theta 2).mul (twoDisk.faces.face j) s.val) D.arrow = a := by
    erw [(theta 2).assoc,e,← (theta 2).assoc,twoDisk.split,(theta 2).left]
  apply congrArg (fun p : (siteCat 2).hom (Fold.small twoDisk) (place C) => (Y.act p).app u)
  exact Subtype.ext ((eq false).trans (eq true).symm)

theorem dropped_compare (k : D.Dropped s) (q : Presents X Y) (h : InjectiveFibrant X)
    (x : (X.obj C.val).obj 0) (u : (Y.obj (place C)).obj 1)
    (e : atEnd u 0 = (q.compare.val (place C)).app x) {w : (Y.obj (pos i)).obj 0}
    (l : (down i Y).app w = (D.mask Y).app (atEnd u 1))
    (p : Fold.Identity twoDisk q ((Y.act s).app w)) :
    compares i ((D.mask Y).app u) ((D.start q).app x) w s := by
  obtain ⟨a,b⟩ := D.dropped_start s k q x
  have t : Fold.Identity twoDisk q ((Y.act s).app ((D.start q).app x)) :=
    Fold.identity_of_rel twoDisk q (x := a) (.of_eq b.symm)
  have c := ends_match i (g := (D.mask Y).app u)
    (((D.boundary_start q x).trans (congrArg (D.mask Y).app e.symm)).trans
      (Pasting.Arc.natural _ _ _)) (l.trans (Pasting.Arc.natural _ _ _)) s
  exact Fold.joins_over twoDisk q h (top_boundary 2) endsOn ((D.slot s Y).app u)
    (D.dropped_mask s k u) t p c.1 c.2

end CollapseMap

end Binary

end
end WeakUnits.Theta.Positive.PureSite
