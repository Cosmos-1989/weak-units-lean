module
public import WeakUnits.GeneratingGlobes
public import WeakUnits.ChangeOnGlobes
public import WeakUnits.NamedOccurrences
public import WeakUnits.SubstitutedPaths

@[expose] public section

/-! # Families of comparisons on the pure site and their restrictions to one word -/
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

structure Source (Y : Pre (siteCat n)) where
  shape : SetPre (siteCat n)
  terms : Range shape
  generators : AtomicFamily terms.start
  maps : Fin 2 → (space (sections terms.right) Y).obj 0

namespace Source
variable (S : Source Y) (w : S.terms.New)

abbrev boundary := S.terms.filtration.boundary w
abbrev piece := S.terms.filtration.piece w
abbrev base := sections (S.terms.before w).left
abbrev roots : Below (S.base w) (S.piece w) := S.terms.ground w
abbrev join : Below (S.boundary w) (S.piece w) := S.terms.filtration.attach w
abbrev faces := S.terms.endpoints S.maps w
abbrev ends := S.terms.ends S.maps w
abbrev lower := S.terms.lowerEnds S.maps w

abbrev Ready := S.terms.Ready S.maps w
abbrev Prior := S.terms.Prior S.maps w
abbrev Seed := S.terms.Seed S.maps w
abbrev Connected := S.terms.Connected w
abbrev Relative := S.terms.Relative S.maps

theorem generators_before : AtomicFamily (S.terms.before w).start :=
  fun _ k => S.generators k.1

abbrev globes := (S.generators_before w).globes

abbrev Input (g : (space (S.base w) Y).obj 1) :=
  ∀ j, (select Y (S.roots w)).app (S.faces w j) = atEnd g j

theorem prior_path (k : InjectiveFibrant Y) (d : S.Prior w)
    (g : (space (S.base w) Y).obj 1) (h : S.Input w g) :
    ∃ t : (space (S.boundary w) Y).obj 1, (∀ j, atEnd t j = S.lower w j) ∧
      (select Y (S.terms.before w).initial).app t = g := by
  obtain ⟨s⟩ := Acyclic.point (S.terms.lower S.maps w k d g h)
  exact Indexed.edge s

theorem change (k : InjectiveFibrant Y) (g : (space (S.base w) Y).obj 1) (h : S.Input w g)
    (e : Fin 2 → (space (S.piece w) Y).obj 0)
    (r : ∀ j, Globes.Representatives (S.globes w) (S.roots w)
      (Globes.pair (S.faces w j) (e j)))
    (l : ∀ i, Nonempty ((r 0).letters i)) (t : (space (S.piece w) Y).obj 1)
    (v : ∀ j, atEnd t j = e j)
    (u : (select Y (S.globes w).old).app g =
      (select Y (S.globes w).old).app ((select Y (S.roots w)).app t)) :
    ∃ s, (∀ j, atEnd s j = S.faces w j) ∧ (select Y (S.roots w)).app s = g := by
  obtain ⟨s,a,b,c⟩ := Globes.change k (r 0) l (r 1) (h 0) (h 1) u ⟨t,v 0,v 1,rfl⟩
  refine ⟨s,?_,c⟩
  intro j
  have q : j = 0 ∨ j = 1 := by omega
  rcases q with rfl | rfl
  · exact a
  exact b

end Source


end Term

end
end WeakUnits.Theta.Positive.PureSite
