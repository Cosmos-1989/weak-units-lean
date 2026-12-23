module
public import WeakUnits.FactorOverlap

@[expose] public section

/-! # The principal attachment for a composite with all proper factors already present -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

namespace Step
variable (A : Step p)

abbrev other := Fresh (adjoin A.smaller A.topCell)

theorem outside (i : A.other) : ¬ A.smaller.has i.label :=
  fun h => i.out (.inl h)

theorem nonglobe (i : A.other) : ¬ (system n).globe i.src := by
  intro g
  have e := high_globe g (high (A.outside i))
  rcases i with ⟨a,s,h⟩
  change a = peak n at e
  subst a
  have r : s = A.topCell := Subtype.ext ((total_peak s.val).symm.trans
    (new_total (s := s) (fun u => h (.inl u)) (peak_high n)))
  exact h ((congrArg (adjoin A.smaller A.topCell).has r).mpr (occurs _ _))

def stage : Stage A.smaller where
  globe := ⟨_,A.topCell,A.new_top⟩
  atomic := A.atomic
  leg i := principal (high (A.outside i))
  value i := Subtype.ext (new_total (A.outside i) _)
  unique i f h := by
    apply principal_unique
    apply Classical.byContradiction
    intro e
    exact A.new_top ((congrArg A.smaller.has h).mp ((old_iff (A.outside i) f).mpr e))

theorem proper : A.stage.Proper (system n) :=
  ⟨A.nonglobe,fun i => overlap (A.outside i)⟩

theorem active {i j : A.stage.punctured.Obj} (f : A.stage.punctured.Hom i j) :
    (system n).active f.val := by
  apply Classical.byContradiction
  intro h
  exact A.outside i ((congrArg A.smaller.has f.property).mp ((old_iff (A.outside j) f.val).mpr h))

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
