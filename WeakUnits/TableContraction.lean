module
public import WeakUnits.TableEquivalence

@[expose] public section

/-! # Contraction on the actual nerve by the common refinement operator -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

open Native.Diagram Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)

theorem table_contraction (D : Widths U) (h : Centred (Tiling.Refines (x := x))) :
    Nonempty (Bar.Contracts (tableCategory x)) := by
  obtain ⟨b,f,i,j,_,_⟩ := h.operator refl trans (antisymm D)
  let F : Ordinary.Fun (tableCategory x) (tableCategory x) :=
    { obj := f
      map := fun u => ⟨j _ _ u.down⟩
      one := fun _ => rfl
      mul := fun _ _ => rfl }
  exact ⟨Bar.Contracts.cone (x := b) (F := F) ⟨fun a => ⟨(i a).1⟩,fun _ => rfl⟩
    ⟨fun a => ⟨(i a).2⟩,fun _ => rfl⟩⟩

theorem contracts (D : Widths U) (h : Centred (Tiling.Refines (x := readDisk p))) :
    Nonempty (Bar.Contracts (presentations p)) := by
  obtain ⟨k⟩ := table_contraction D h
  refine ⟨k.retract (toTables p) (fromTables D p) ?_⟩
  rw [to_from]
  exact ⟨fun i => (presentations p).one i,fun f =>
    ((presentations p).right f).trans ((presentations p).left f).symm⟩

theorem contractible_cases (D : Widths U) (p : Alphabet.Word (FreeSource.two G))
    (h : (∃ a b, H a b (readDisk p)) ∨
      ((¬ ∃ g : G (readDisk p).wall, includeGen U.next g = (readDisk p).val) ∧
        number D (readDisk p) ≤ 1)) :
    Nonempty (Bar.Contracts (presentations p)) := by
  apply contracts D
  rcases h with ⟨a,b,k⟩|⟨v,w⟩
  · exact joined_at_seam D k
  exact small_joins D _ v w

end
end WeakUnits.Cells.Plane.Tiling
