module
public import WeakUnits.BinaryDegeneration

@[expose] public section

/-! # Degeneracies for horizontal unit products and the two vertical unit laws -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Binary
open Pasting.Arc (atEnd Joins Rel)
open Collapse.Wreath

variable {i : Fin 2} {C : IndexShape} {X : Pre (theta 2)} {Y : Pre (siteCat 2)}
    {m : Nat} {a b : (siteCat 2).Obj}

theorem low_positive {U V : (theta 2).Obj} (f : (theta 2).hom U V)
    (h : (height 2).low U) (k : Increasing (Hom.outer f)) : (site 2).has f :=
  ⟨k,fun j _ _ => ⟨Increasing.of_hits fun z => False.elim (h j z),fun _ _ _ => trivial⟩⟩

abbrev wires : IndexShape :=
  ⟨block 2 (theta 1).pt,pure_block (pure_globe 1 _ (Disks.point 1)) 2⟩

abbrev globe : IndexShape :=
  ⟨(topGlobe 2).obj,pure_globe 2 _ (topGlobe 2).globe⟩

def flatten : CollapseMap 0 wires where
  arrow := (⟨Arrow.ident 2, fun _ _ _ => (theta 1).last _⟩ :
    Hom (block 2 (topGlobe 1).obj) (block 2 (theta 1).pt))
  visible _ h p := low_positive _ h p.1

def merge (j : Fin 2) : CollapseMap 1 globe where
  arrow := (⟨Arrow.ident 1,fun _ _ _ => includeArrow base
      (triangle 0 j.val 1 (Nat.zero_le _) (Nat.le_of_lt_succ j.isLt) (Nat.le_refl _))⟩ :
    Hom (block 1 (shape 1 0)) (block 1 (topGlobe 1).obj))
  visible _ h p := low_positive _ h p.1

theorem flat_drops (s : (siteCat 2).hom (peak 2) (pos 0)) : flatten.Dropped s := by
  refine ⟨⟨s.val.outer,fun _ _ _ => (theta 1).last _⟩,?_⟩
  exact horizontal_ext rfl

end Binary

end
end WeakUnits.Theta.Positive.PureSite
