module
public import WeakUnits.ComparisonSubstitution
public import WeakUnits.GeneratorPaths

@[expose] public section

/-! # Obtaining a comparison at the original word from the smaller padded factors -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

open Pasting.Arc (atEnd Joins)
open Pasting.Fillers (Acyclic)
open Bar
variable {Y : Pre (siteCat n)}

namespace Source
variable (S : Source Y) (w : S.terms.New)

namespace Substitution
variable {S : Source Y} {w : S.terms.New} (F : S.Substitution w)

abbrev inputEnds (j : Fin 2) :=
  (select Y (F.target.roots F.word)).app (F.target.faces F.word j)

def onLower (g : (space (skeletonOf F.target.shape) Y).obj 1) :
    (space (skeletonOf S.shape) Y).obj 1 where
  val s h := g.val (F.map.app s) h
  natural f s h := (g.congr _ ((skeletonOf F.target.shape).stable f
    (s := F.map.app s) h) (F.map.natural f s)).trans (g.natural f _ _)

/-- For a path on the old generators we need only the matching lower
    path and the individual generating-globe tests in the new alphabet. -/
def Inputs : Prop :=
  ∀ g : (space (S.base w) Y).obj 1, S.Input w g →
  ∃ l : (space (skeletonOf F.target.shape) Y).obj 1,
    (select Y (S.globes w).old).app g = F.onLower l ∧
    (∀ j, (select Y (F.target.globes F.word).old).app (F.inputEnds j) = atEnd l j) ∧
    ∀ j, Globes.runs (F.target.globes F.word) F.inputEnds l j

structure Padding where
  null : F.Null
  inputs : F.Inputs
  representatives : ∀ j, Globes.Representatives (S.globes w) (S.roots w)
    (Globes.pair (S.faces w j) (F.faces j))
  available : ∀ i, Nonempty ((representatives 0).letters i)

theorem seed (d : F.Padding) (k : Target 2 Y) (c : S.Connected w) (u : F.target.Prior F.word) :
    S.Seed w := by
  intro g h
  obtain ⟨l,r,j,v⟩ := d.inputs g h
  obtain ⟨a,b,z⟩ := Globes.choose _ _ _ j v
  obtain ⟨t,f,x⟩ := F.pulled k c d.null u a (fun y => (b y).symm)
  exact S.change w k.fibrant.injective g h F.faces d.representatives d.available t f
    (r.trans ((congrArg F.onLower z.symm).trans x.symm))

end Substitution

end Source


end Term

end
end WeakUnits.Theta.Positive.PureSite
