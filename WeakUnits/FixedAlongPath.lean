module
public import WeakUnits.MovingUnitFaces
public import WeakUnits.ProductComponents

@[expose] public section

/-! # Homotopies of labellings preserve the test relative to the moving globular boundary -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

open Pasting.Arc (atEnd Across)
variable {M : System S (site n)} {X : Pre (theta n)} {m : Nat}
    (D : Disks.Pair n)

variable {p q : Mor (M.space a) (restrict (site n) X)}
    (s : ((M.space a).maps (restrict (site n) X)).obj 1)

def readEdge {x} (u : (M.atShape x).X a) : (X.obj x).obj 1 :=
  (s.val x).app (m := 1) (u,Pasting.Arrow.ident 1)

theorem read_end {x} (u : (M.atShape x).X a) (i) :
    atEnd (readEdge s u) i = ((Mor.forget (atEnd s i)).val x).app (m := 0) u :=
  ((s.val x).natural (Pasting.Cylinder.const i 0) (u,Pasting.Arrow.ident 1)).symm

theorem along (k : Fibrant (restrict (site n) X))
    (t : (M.atShape D.high).X a) (i j : Fin 2)
    (l : Fixed D (Mor.forget (atEnd s i)) t) :
    Fixed D (Mor.forget (atEnd s j)) t := by
  obtain ⟨v,e,g⟩ := l
  have h (b) : (X.act (D.faces.face b)).app (readEdge s t) = readEdge s v :=
    (s.natural _ (inert_mem n _ (D.faces.embedded b)) (n := 1)
      (t,Pasting.Arrow.ident 1)).symm.trans (congrArg (readEdge s) (e b))
  refine ⟨v,e,?_⟩
  rw [← read_end,← read_end] at g ⊢
  exact move D k h i j g

theorem Fixed.transfer (k : Fibrant (restrict (site n) X)) (t : (M.atShape D.high).X a)
    (e : ((M.space a).maps (restrict (site n) X)).cls p.plain =
      ((M.space a).maps (restrict (site n) X)).cls q.plain) :
    Fixed D p t ↔ Fixed D q t := by
  obtain ⟨u,l,r⟩ := Pasting.Families.lift_eq (Fibrant.mapping_kan k _) e
  have h := Iff.intro (along D u k t 0 1) (along D u k t 1 0)
  rw [l,r] at h
  exact h

end
end WeakUnits.Cells.Native.Recognition
