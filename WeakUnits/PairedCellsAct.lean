module
public import WeakUnits.PairCells

@[expose] public section

/-! # Identity actions on the product at a prescribed pair -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top)
open Labels (point inner room)
open Labels.Joint (individual)
open Recognition (Covers)
open Pasting (HEquiv)
open Assembly (binary_complete)

variable {A : Layer S} {L : Layer T} {h : d < w}
    {U : Tower w A.next n} {V : Tower w L.next n}
    {f : FaceMap R S} {g : FaceMap R T} {a : D}
open Coord
local notation "P" => Step.next (first f g A L)
local notation "Q" => Step.next (second f g A L)

theorem combine_acts (r : U.Recursive) (s : V.Recursive)
    (x : (pair f g A L).X a) {u : Cells.Hom U.layer x.1 x.1} {v : Cells.Hom V.layer x.2 x.2}
    (k : UnitCell h U u) (l : UnitCell h V v) :
    UnitCell h (product P Q U V).obj (x := x) (combine P Q U V (bd x x) u v) := by
  constructor
  · intro y z
    obtain ⟨b,c,rfl⟩ : ∃ b c, combine P Q U V (bd x y) b c = z :=
      ⟨_,_,combine_projections P Q _ z⟩
    unfold times
    erw [combine_mult P Q (high h x x y)]
    exact (combine_equiv P Q r s _ _ _ _ _).mpr ⟨k.1 y.1 b,l.1 y.2 c⟩
  intro y z
  obtain ⟨b,c,rfl⟩ : ∃ b c, combine P Q U V (bd y x) b c = z :=
    ⟨_,_,combine_projections P Q _ z⟩
  unfold times
  erw [combine_mult P Q (high h y x x)]
  exact (combine_equiv P Q r s _ _ _ _ _).mpr ⟨k.2 y.1 b,l.2 y.2 c⟩

theorem unit_pair (r : (step h A U).Recursive) (s : (step h L V).Recursive)
    (x : (pair f g A L).X a) (t : Cells.Hom (product P Q U V).obj.layer x x) :
    UnitCell h (product P Q U V).obj t ↔
      UnitCell h U (x := x.1) ((head (product P Q U V).fst).val _ t) ∧
      UnitCell h V (x := x.2) ((head (product P Q U V).snd).val _ t) := by
  constructor
  · intro b
    have k := (Strict.marked_cells (recursive f g r s) r _).mp (first_marked f g r s)
    have l := (Strict.marked_cells (recursive f g r s) s _).mp (second_marked f g r s)
    exact ⟨k.1 a x t b,l.1 a x t b⟩
  rintro ⟨k,l⟩
  have m := combine_acts r.tail s.tail x k l
  erw [combine_projections P Q (bd x x) t] at m
  exact m

end
end WeakUnits.Cells.Native.Tower.Tensor
