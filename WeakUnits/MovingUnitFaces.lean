module
public import WeakUnits.FixedUnitLabels
public import WeakUnits.PairedLifting
public import WeakUnits.EdgeSquare

@[expose] public section

/-! # Moving a relative path to a degeneracy along a change of both faces -/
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

abbrev proj (X : Pre (theta n)) :=
  GlobeTest.both (restrict (site n) X) D.faces.face (fun i => inert_mem n _ (D.faces.embedded i))

theorem collapse (v : (X.obj D.low).obj m) (i) :
    (X.act (D.faces.face i)).app ((X.act D.down).app v) = v :=
  (X.comp _ _ v).trans ((congrArg (fun f => (X.act f).app v) (D.split i)).trans (X.ident v))

theorem across {x : (X.obj D.low).obj 0} {y : (X.obj D.high).obj 0} :
    Twin.Motion X D.faces.face D.down x y ↔ Across (proj D X) y ((X.act D.down).app x) := by
  constructor
  · rintro ⟨u,l,r,s⟩
    exact ⟨u,l,r,(proj D X).app ((X.act D.down).app x),Subtype.ext (funext fun i =>
      (s i).trans (congrArg (fun z => (X.obj D.low).constant z 1) (collapse D x i).symm))⟩
  rintro ⟨u,l,r,s⟩
  have w := s.atEnd 1
  rw [r] at w
  exact ⟨u,l,r,fun i => (congrFun (congrArg Subtype.val w) i).trans
    (congrArg (fun z => (X.obj D.low).constant z 1) (collapse D x i))⟩

theorem move (k : Fibrant (restrict (site n) X))
    {u : (X.obj D.high).obj 1} {v : (X.obj D.low).obj 1}
    (e : ∀ i, (X.act (D.faces.face i)).app u = v) (i j : Fin 2)
    (s : Twin.Motion X D.faces.face D.down (atEnd v i) (atEnd u i)) :
    Twin.Motion X D.faces.face D.down (atEnd v j) (atEnd u j) := by
  have p : (proj D X).app u = (proj D X).app ((X.act D.down).app v) :=
    Subtype.ext (funext fun b => (e b).trans (collapse D v b).symm)
  rw [across,Pasting.Arc.natural] at s ⊢
  exact Pasting.Arc.slide (GlobeTest.both_kan _ _ _ k) p i j s

end
end WeakUnits.Cells.Native.Recognition
