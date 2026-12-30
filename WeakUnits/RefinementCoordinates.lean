module
public import WeakUnits.MatchingTableRows

@[expose] public section

/-! # Mutually inverse grouping and refinement maps including all labels -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

variable {a b : Picture p}

def coordinates (g : Ref a.label b.label) :
    {f // Grouping.Matches (read a) (read b) f} := by
  refine ⟨group (X := a.shape) (Y := b.shape) g.map g.pos g.act,(matches_iff a b _).mpr ?_⟩
  unfold Tiling.pull
  have eq (k : Theta.Hom a.shape.outer b.shape.outer) (hk : (site 2).has k)
      (e : k = g.map) : Panel.restrict (X := a.shape) k hk b.label = a.label := by
    subst k
    exact g.eq
  exact eq _ _ (arrow_group g.map g.pos g.act)

def realize (r : {f // Grouping.Matches (read a) (read b) f}) : Ref a.label b.label :=
  let f : Grouping (sizeOfShape a.shape) (sizeOfShape b.shape) := r.val
  ⟨arrow f,positive f,Tiling.active f,(matches_iff a b f).mp r.property⟩

theorem map_coordinates (g : Ref a.label b.label) :
    realize (a := a) (b := b) (coordinates (a := a) (b := b) g) = g :=
  Ref.ext (arrow_group (X := a.shape) (Y := b.shape) g.map g.pos g.act)

theorem coordinates_map (r : {f // Grouping.Matches (read a) (read b) f}) :
    coordinates (a := a) (b := b) (realize r) = r :=
  Subtype.ext (group_arrow (X := a.shape) (Y := b.shape) r.val)

theorem refines_iff (a b : Picture p) :
    Tiling.Refines (read a) (read b) ↔ Nonempty (Ref a.label b.label) :=
  ⟨fun ⟨f,e⟩ => ⟨realize (a := a) (b := b) ⟨f,e⟩⟩,fun ⟨g⟩ =>
    ⟨_,(coordinates (a := a) (b := b) g).property⟩⟩

theorem tables (t : Table x) : ∃ a : Picture (disk x), read a = t :=
  read_onto (p := disk x) t

end
end WeakUnits.Cells.Plane.Tiling
