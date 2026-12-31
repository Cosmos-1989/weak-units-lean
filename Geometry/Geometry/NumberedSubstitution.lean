module
public import Geometry.NumberedSums
public import Geometry.RecoveredIdealFlags

@[expose] public section

/-! # Renumbering a substitution and restricting lower sets to the two factors -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook Steps3)
open Words Orders Factorizations
noncomputable section
open Rewriting.Marked (precedes)
variable (P : Globes.Internal.Computad)
variable {a b c : (Globes.cells 3 3).obj P.T} {d : Rewriting.Axis}
variable {l k m : Steps3 P.syntax₃}
theorem merge_rename {x y z : Steps3 P.syntax₃} (t : P.Product d a b c)
    (f : P.Runs₃ a l) (g : P.Runs₃ b k) (h : P.Runs₃ c m)
    (u : P.Runs₃ a x) (v : P.Runs₃ b y) (w : P.Runs₃ c z) :
    P.rename h w ∘ merge P t f g h =
      merge P t u v w ∘ Sum.map (P.rename f u) (P.rename g v) := by
  funext i
  apply (position P c w).injective
  simp only [Function.comp_apply,position_rename,merge_position]
  cases i <;> simp only [Sum.map_inl,Sum.map_inr,position_rename]

def restrictLeft (t : P.Product d a b c) (s : LowerSet (Occ P c)) :
    LowerSet (Occ P a) :=
  ⟨{i | lemma_3_3 P t (.inl i) ∈ s},fun _ _ q => s.lower
    ((lemma_3_3 P t).monotone (Sum.inl_mono q))⟩

def restrictRight (t : P.Product d a b c) (s : LowerSet (Occ P c)) :
    LowerSet (Occ P b) :=
  ⟨{i | lemma_3_3 P t (.inr i) ∈ s},fun _ _ q => s.lower
    ((lemma_3_3 P t).monotone (Sum.inr_mono q))⟩

theorem merge_cuts (t : P.Product d a b c) (f : P.Runs₃ a l) (g : P.Runs₃ b k)
    (h : P.Runs₃ c m) (s : LowerSet (Occ P c)) :
    (Occurrence.select s ∘ P.name h) ∘ merge P t f g h = Sum.elim
      (Occurrence.select (restrictLeft P t s) ∘ P.name f)
      (Occurrence.select (restrictRight P t s) ∘ P.name g) := by
  funext i
  simp only [Function.comp_apply,merge_name]
  cases i <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,select_iff] <;> rfl

end
end WeakUnits.Geometry.Subdivision.StrictHistories
