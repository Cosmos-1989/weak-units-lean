module
public import WeakUnits.ReplacementLetters

@[expose] public section

/-! # Restricting three-cell coverage to the components of equivalences -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison


open Thicken
variable {X : Pre (theta 3)} {R : Pre (siteCat 3)} {q : Presents X R}
    {K : U.Ends → Type} {Q : Choices K}
    {b : Scene K (Lower.restrict R) 0}

namespace Replacements
variable (F : Replacements Q b)

open Fold.Top (three)

/-- Ordinary coverage of the three-cells between each strict value and its
    proposed replacement, before extracting the equivalence components. -/
def Covers : Prop := ∀ w x y (t : (R.obj (Fold.large three)).obj 0),
  (R.act (Fold.face three false)).app t = Change.endpoints b w x y 0 →
  (R.act (Fold.face three true)).app t = Change.endpoints b w x y 1 →
  ∃ i, Pasting.Arc.Rel (Fold.projection three R) (F.value w x y i) t

def read (w x y) (i : F.valid q w x y) : (Fold.Top.Cells q).obj 0 :=
  ⟨F.value w x y i.val,i.property⟩

theorem represents (p : F.Covers) (w x y) (t : (Fold.Top.Cells q).obj 0)
    (l : (R.act (Fold.face three false)).app t.val = Change.endpoints b w x y 0)
    (r : (R.act (Fold.face three true)).app t.val = Change.endpoints b w x y 1) :
    ∃ i : F.valid q w x y,
      Pasting.Arc.Rel (Fold.projection three R) (F.read w x y i).val t.val := by
  obtain ⟨i,h⟩ := p w x y _ l r
  obtain ⟨v,j,k,_⟩ := Pasting.Arc.Rel.compress (evaluate_fib q.fibrant _) h
  have z := (congrArg (R.obj (Fold.large three)).cls j).symm.trans
    ((Pasting.Arc.same v).trans (congrArg (R.obj (Fold.large three)).cls k))
  have s : (Fold.invertible three q).has (F.value w x y i) :=
    Pasting.ComponentsOf.saturated (Fold.image three q)
      (((R.obj _).quotient_zero _).trans (z.symm.trans ((R.obj _).quotient_zero _).symm)) t.property
  exact ⟨⟨i,s⟩,h⟩

end Replacements

end Comparison

end
end WeakUnits.Cells.Plane
