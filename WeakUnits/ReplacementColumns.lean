module
public import WeakUnits.ThickenedColumns

@[expose] public section

/-! # The same test for labelled three-cells after injective replacement -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat}


namespace Thicken
open Collapse.Wreath

open Fold.Top (three)
variable {X : Pre (theta 3)} {Y : Pre (siteCat 3)} (q : Presents X Y)

open Boundary (under good column_mem)
open Pasting.ComponentsOf (saturated image_iff image_zero)

variable (s : (cat 2).Obj)
def spot (i : Fin s.val.len) (j : Fin (s.val.slot i).len) :
    (siteCat 3).hom (Fold.large three) (some ((index 2).obj s)) :=
  ⟨position s.val i j,member s.val i j⟩

def test {m} (t : (Y.obj (some ((index 2).obj s))).obj m) :=
  ∀ i j, (Fold.invertible three q).has ((Y.act (spot s i j)).app t)

theorem at_image {m} (t : (X.obj ((raise 2).obj s.val)).obj m) :
    ((systemOf q).part (some s)).has ((q.compare.val (some ((index 2).obj s))).app t) ↔
      (X.act ((shrink 2).val s.val)).saturation.has t :=
  image_iff (i := Pasting.identity _) (j := q.compare.val (some ((index 2).obj s)))
    (f := X.act ((shrink 2).val s.val)) (g := (degeneracy q).val (some s)) (fun _ => rfl)
    ⟨Pasting.identity _,.refl _,.refl _⟩ (q.equivalence _) t

theorem at_cell {m} (t : (X.obj three.high).obj m) :
    (Fold.invertible three q).has ((q.compare.val (Fold.large three)).app t) ↔
      (X.act three.down).saturation.has t :=
  image_iff (i := Pasting.identity _) (j := q.compare.val (Fold.large three))
    (f := X.act three.down) (g := Fold.image three q) (fun _ => rfl)
    ⟨Pasting.identity _,.refl _,.refl _⟩ (q.equivalence _) t

theorem spot_test (k : SegalFibrant (Support.thetaSystem 3) X) (c : Fold.Complete three X)
    (t : (Y.obj (some ((index 2).obj s))).obj 0) :
    ((systemOf q).part (some s)).has t ↔ test q s t := by
  obtain ⟨a,e⟩ := (q.equivalence ((index 2).obj s)).onto t
  let r := (q.compare.val (some ((index 2).obj s))).app a
  have d : (Y.obj _).quotient.app r = (Y.obj _).quotient.app t :=
    ((Y.obj _).quotient_zero _).trans (e.trans ((Y.obj _).quotient_zero _).symm)
  have g : Pasting.ComponentsOf.Closed ((systemOf q).part (some s)) := (systemOf q).closed (some s)
  refine Iff.trans ⟨g d.symm,g d⟩ ((at_image q s a).trans ?_)
  refine (original_test s.val k c a).trans (forall_congr' fun i => forall_congr' fun j => ?_)
  refine (at_cell q ((X.act (position s.val i j)).app a)).symm.trans ?_
  let v := Y.act (spot s i j)
  have m := (q.compare.natural (spot s i j) a)
  have h : Pasting.ComponentsOf.Closed (Fold.invertible three q) := saturated (Fold.image three q)
  have w := (congrArg (Y.obj (Fold.large three)).quotient.app m).trans
    ((v.quotient_natural r).trans ((congrArg v.components d).trans (v.quotient_natural t).symm))
  exact ⟨h w,h w.symm⟩

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
