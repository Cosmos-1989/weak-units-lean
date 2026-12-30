module
public import Geometry.IntrinsicTopDecomposition
public import Geometry.StrictOrderSums
public import WeakUnits.InternalDiscreteLetters

@[expose] public section

/-! # Antichains as internal cells with an unordered finite set of occurrences -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T)

def Unordered (a : Globes.TopCells 3 P.T) := ∀ i j : Occ P a, i ≤ j → i = j

theorem unordered_iff : Unordered P a ↔ P.Independent a := by
  constructor
  · exact fun h i j e => ne_of_lt (show (⟨i⟩ : Occ P a) < ⟨j⟩ from e)
      (h _ _ (le_of_lt (show (⟨i⟩ : Occ P a) < ⟨j⟩ from e)))
  intro h i j e
  exact e.resolve_right (h i.name j.name)

theorem unordered_id (x : (Globes.cells 3 2).obj P.T) :
    Unordered P (Globes.topIdentity 2 P.T x) :=
  (unordered_iff P _).mpr (P.independent_id x)

theorem unordered_product {b c : Globes.TopCells 3 P.T} {d : Rewriting.Axis}
    (h : P.Product d a b c) : Unordered P c ↔ Unordered P a ∧ Unordered P b := by
  rw [unordered_iff,unordered_iff,unordered_iff]
  exact P.independent_product h

abbrev Antichains := {v : Globes.TopCells 3 P.T // Unordered P v}

def letters : P.C.barPlane.Globe₂ ≃ Antichains P where
  toFun p := ⟨(P.expand p).val,(unordered_iff P _).mpr (P.expand p).property⟩
  invFun u := P.compress ⟨u.val,(unordered_iff P _).mp u.property⟩
  left_inv _ := P.compress_expand _
  right_inv u := Subtype.ext (congrArg (fun w : P.DiscretePart => w.val)
    (P.expand_compress ⟨u.val,(unordered_iff P _).mp u.property⟩))

theorem exterior (p : P.C.barPlane.Globe₂) :
    (P.spatial (letters P p).val).src = p.src ∧
      (P.spatial (letters P p).val).dst = p.dst :=
  (P.expand_spec _).2

theorem old_generator (i : P.I) :
    (letters P (P.C.barPlane.letter₂ (.inr i))).val =
      Globes.topIdentity 2 P.T ((Globes.cells 3 2).map P.k (P.s i)) :=
  P.old_letter i

theorem new_generator (z : P.J) :
    (letters P (P.C.barPlane.letter₂ (.inl z))).val = P.u z :=
  P.new_letter z

end
end WeakUnits.Geometry.Subdivision.StrictHistories
