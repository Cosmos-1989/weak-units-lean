module
public import WeakUnits.JoiningFaces

@[expose] public section

/-! # The two input maps exhibit the prescribed pushout in Θ and in the pure subsite -/

namespace WeakUnits.Theta.Positive.PureSite.Binary
open Site Strings Collapse Collapse.Wreath Rect Joining
noncomputable section
variable {n : Nat}

theorem amalgam (n : Nat) (i : Fin n) :
    Amalgam (site n) (rim n i true) (rim n i false) (input n i 0) (input n i 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Joining.horizontal (site n) (topGlobe n).obj
    rw [input_succ,input_succ]
    exact Joining.suspended (ih j)

abbrev joint (i : Fin n) : (cat n).Obj :=
  ⟨seam i,pure_globe _ _ (Disks.pair n i).isLow⟩

abbrev summit (n : Nat) : (cat n).Obj :=
  ⟨(topGlobe n).obj,pure_globe _ _ (topGlobe n).globe⟩

abbrev joinedShape (i : Fin n) : (cat n).Obj := ⟨shape n i,isPure n i⟩

def leg (i : Fin n) (b : Bool) : (cat n).hom (joint i) (summit n) := rim n i b
def sideMap (i : Fin n) (j : Fin 2) : (cat n).hom (summit n) (joinedShape i) := input n i j

theorem pure_amalgam (i : Fin n) :
    Amalgam (arrows n) (leg i true) (leg i false) (sideMap i 0) (sideMap i 1) where
  comm := (amalgam n i).comm
  glued f g e := (amalgam n i).glued f g e
  ext f g e t := (amalgam n i).ext f g e t

end
end WeakUnits.Theta.Positive.PureSite.Binary
