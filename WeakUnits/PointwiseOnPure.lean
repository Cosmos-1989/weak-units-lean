module
public import WeakUnits.PresentedArrows
public import WeakUnits.WeakRightExtension

@[expose] public section

/-! # Weak equivalences detected solely on the pure target -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
open FourNerve
variable {X : Pre (theta 4)}
variable {B : Four.{0}} {W : Pre (siteCat 4)} {w : AtThree.FullLabels B W}
    {Y : Pre (theta 4)} {u : Presents X Z} {t : Presents Y W}
    {p : StrictMap A B} {g : Transform X Y} {r : Transform Z W}

open Pasting (HEquiv)

def OnPure (r : Transform Z W) :=
  ∀ s, HEquiv (r.val (Augmented.coord (region 4) s))

/-- Restriction to rectangles detects pointwise equivalences. -/
theorem on_rectangles {n : Nat} {X Y : Pre (theta n)} (g : Transform X Y)
    (k : SegalFibrant (Support.thetaSystem n) X) (l : SegalFibrant (Support.thetaSystem n) Y) :
    Realization.Pointwise g ↔ ((arrow (site n) g).pull (Rect.rho n)).Weak := by
  refine ⟨fun h x => h _,?_⟩
  intro h x
  have z := Ran.map_weak (F := Rect.rho n) ((arrow (site n) g).pull (Rect.rho n))
    (fun _ => object_kan k.injective _) (fun _ => object_kan l.injective _) h
  refine HEquiv.cancel_right (Ran.density n l x) ?_
  change HEquiv (((arrow (site n) g).seq (Ran.unit (Rect.rho n)
    (Positive.restrict (site n) Y))).val x)
  rw [← Ran.unit_natural]
  exact (Ran.density n k x).comp (z x)

theorem Over.pointwise_iff (a : Over u t g r) (k : Outer.CompleteSegal X)
    (l : Outer.CompleteSegal Y) : Realization.Pointwise g ↔ OnPure r := by
  have h (x) := JointSite.eval_path a (Augmented.coord (region 4) x)
  constructor
  · intro b x
    exact HEquiv.cancel_left (u.equivalence x)
      (HEquiv.transport (h x) ((b x.val).comp (t.equivalence x)))
  intro b
  apply (on_rectangles g k.fibrant l.fibrant).mpr
  intro y
  let x := (rectangles 4).obj y
  exact HEquiv.cancel_right (t.equivalence x)
    (HEquiv.transport (h x).symm ((u.equivalence x).comp (b x)))

namespace PresentedArrows
variable {J : Category.{0,0}} {R : Target J (siteCat 4)}
    {D : J.Obj → Four.{0}} {F : StrictAction D} (P : PresentedArrows R) (b : Labelled F R)
    (c : ∀ a, ComponentComparison (b.mark a))
include P c

theorem detects {a d} (j : J.Hom a d) :
    StrictMap.Weak (F.res j) ↔ OnPure (R.res j) := by
  obtain ⟨_,h⟩ := P.lifts j
  exact (P.weak_iff b c j h).trans (h.pointwise_iff (P.complete d) (P.complete a))

end PresentedArrows

end
end WeakUnits.Theta.Indexed
