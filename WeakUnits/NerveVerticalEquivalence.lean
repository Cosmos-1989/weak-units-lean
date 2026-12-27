module
public import WeakUnits.NerveLocalPaths

@[expose] public section

/-! # A trivial fibration after replacement, jointly and in every string degree -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

variable {X Y : Space.{1} 1}
    {f : Hom X Y} {g : Hom Y X}

def restrictLayer (S : Part X) (k : Nat) : Part (layer X k) where
  has x := S.has x
  stable _ _ _ h := S.stable _ _ h

theorem Homotopic.level {a b : Hom X Y} (e : Homotopic a b) (k) :
    Homotopic (levelMap a k) (levelMap b k) := by
  induction e with
  | edge h => exact .edge (A := layer X k) (levelMap h k)
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

theorem Local.level {a b : Hom X Y} (e : Local a b) (k) :
    Local (levelMap a k) (levelMap b k) := by
  intro d
  obtain ⟨S,l,w⟩ := e ⟨d.I,fun i => (k,d.shape i),d.degree,d.val⟩
  exact ⟨restrictLayer S k,l,w.level k⟩

structure Resolved (f : Hom X Y) : Prop where
  joint : Trivial (compare f)
  degree : ∀ k, Trivial (compare (levelMap f k))

theorem resolve (l : Local (Hom.id X) (f.comp g)) (r : Homotopic (g.comp f) (Hom.id Y)) :
    Resolved f :=
  ⟨comparison l r,fun k => comparison (g := levelMap g k) (l.level k) (r.level k)⟩

open Rewriting.Construction.Tower.Replacement
open Theta.Indexed.SmallTests (folded_chain tam_chain)
open Theta.Positive.Rect.Multi (realizeFour chooseFour four_laws split_four)
open Tamsamani.Coordinates.Completion (toTam fromTam tamsamani_section sets_laws)

theorem realization_resolved : Resolved (nerveMap realizationFunctor) :=
  resolve Selected.realization (Selected.chain weak_laws section_chain).symm

theorem four_resolved : Resolved (nerveMap realizeFour) :=
  resolve (g := nerveMap chooseFour) (Selected.through folded_chain) (Selected.chain four_laws split_four).symm

theorem tam_resolved : Resolved (nerveMap toTam) :=
  resolve (g := nerveMap fromTam) (Selected.through tam_chain)
    (Selected.chain (sets_laws 4) tamsamani_section).symm

end
end WeakUnits.Rezk.Kan
