module
public import WeakUnits.SingleColumnOrder

@[expose] public section

/-! # The horizontal alternative in terms of interval data -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

theorem horizontal (D : Widths U) (x : Tile G) :
    Function.Injective (asTable (x := x)) ∧
    (∀ a b : StringOf x, Tiling.Refines (asTable a) (asTable b) ↔ ColumnRefines a b) ∧
    ((∀ a b, ¬ H a b x) ↔ Function.Surjective (asTable (x := x))) ∧
    (∀ a b, H a b x → Centred (Tiling.Refines (x := x))) := by
  refine ⟨asTable_injective,column_refines,⟨fun h => columns_onto (fun {a b} => h a b),
    fun h => (one_column_iff D x).mp ?_⟩,fun _ _ => joined_at_seam D⟩
  intro a
  obtain ⟨s,rfl⟩ := h a
  rfl

theorem strings_order (D : Widths U) (x : Tile G) :
    (∀ a : StringOf x, ColumnRefines a a) ∧
    (∀ a b c : StringOf x, ColumnRefines a b → ColumnRefines b c → ColumnRefines a c) ∧
    (∀ a b : StringOf x, ColumnRefines a b → ColumnRefines b a → a = b) := by
  simp only [← column_refines]
  exact ⟨fun _ => refl _,fun _ _ _ => trans,
    fun _ _ f g => asTable_injective (antisymm D f g)⟩

theorem strings_centred (D : Widths U) (x : Tile G) (h : ∀ a b, ¬ H a b x)
    (a : ¬ ∃ g : G x.wall, includeGen U.next g = x.val) (v : number D x ≤ 1) :
    Centred (ColumnRefines (x := x)) := by
  have o := (horizontal D x).2.2.1.mp h
  let f (t : Table x) := (o t).choose
  have e (t : Table x) : asTable (f t) = t := (o t).choose_spec
  refine (small_joins D x a v).along f (fun b => ⟨asTable b,asTable_injective (e _)⟩) ?_
  intro b c
  rw [← column_refines,e,e]

end
end WeakUnits.Cells.Plane.Tiling
