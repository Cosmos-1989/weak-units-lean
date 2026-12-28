module
public import WeakUnits.MatchingUnique
public import WeakUnits.DiscreteGlobeLabels

@[expose] public section

/-! # The canonical bijection between sequences of actual boundary pairs -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

abbrev OnGrid (U : Pre (grid n)) (m : Nat) := Σ W, Boxes U m W
abbrev OnSets (X : Space.{0} n) (m : Nat) := Σ Z, Homs X m Z

variable (p : Link U X)

def Correspond (b : OnGrid U m) (h : OnSets X m) : Prop :=
  ∃ l : Link b.1 h.1, Matches p b.2 h.2 l

theorem grid_exists (b : OnGrid U m) : ∃ h, Correspond p b h := by
  obtain ⟨Z,h,l,r⟩ := p.at_grid b.2
  exact ⟨⟨Z,h⟩,l,r⟩

theorem sets_exists (h : OnSets X m) : ∃ b, Correspond p b h := by
  obtain ⟨W,b,l,r⟩ := p.at_hom h.2
  exact ⟨⟨W,b⟩,l,r⟩

def toSets (b : OnGrid U m) : OnSets X m := Classical.choose (grid_exists p b)
def toGrid (h : OnSets X m) : OnGrid U m := Classical.choose (sets_exists p h)

theorem matches_grid (b : OnGrid U m) : Correspond p b (toSets p b) :=
  Classical.choose_spec (grid_exists p b)

theorem matches_sets (h : OnSets X m) : Correspond p (toGrid p h) h :=
  Classical.choose_spec (sets_exists p h)

variable {p} {b : OnGrid U m} {h : OnSets X m}

theorem Correspond.forward (v : Correspond p b h) : toSets p b = h := by
  obtain ⟨_,a⟩ := matches_grid p b
  obtain ⟨_,c⟩ := v
  obtain ⟨i,e,_⟩ := a.grid_unique c rfl
  exact Sigma.ext i e

theorem Correspond.backward (v : Correspond p b h) : toGrid p h = b := by
  obtain ⟨_,a⟩ := matches_sets p h
  obtain ⟨_,c⟩ := v
  obtain ⟨i,e,_⟩ := a.hom_unique c rfl
  exact Sigma.ext i e

theorem inverse_on_grid (p : Link U X) (b : OnGrid U m) :
    toGrid p (toSets p b) = b := (matches_grid p b).backward

theorem inverse_on_sets (p : Link U X) (h : OnSets X m) :
    toSets p (toGrid p h) = h := (matches_sets p h).forward

end
end WeakUnits.Tamsamani.Fibres
