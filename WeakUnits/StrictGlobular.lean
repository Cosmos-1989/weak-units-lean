module
public import WeakUnits.FamilyLaws
public import WeakUnits.GeneratingTower

@[expose] public section

/-! # Actual globular operations in all four directions on a strict Θ₄ nerve -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}

namespace Family

variable (K : SetPre (theta 4)) (h : StrictSegal (Support.thetaSystem 4) K)

noncomputable abbrev zero := start K h
noncomputable abbrev one := (zero K h).next
noncomputable abbrev two := (one K h).next
noncomputable abbrev three := (two K h).next
noncomputable abbrev four := (three K h).next

noncomputable def globular : Four where
  O := K.obj (theta 4).pt
  one := (one K h).vertices
  two := (two K h).vertices
  three := (three K h).vertices
  four := (four K h).vertices

end Family

end WeakUnits.Cells

namespace WeakUnits.Rewriting.Construction.Tower
open Theta Theta.Site
variable {X : Pre (theta 4)} (R : Tower X)

noncomputable def globular (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) : Cells.Four :=
  Cells.Family.globular R.nerve (R.conclusion f k).strict

end WeakUnits.Rewriting.Construction.Tower
