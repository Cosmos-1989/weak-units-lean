module
public import WeakUnits.OneColumnStrings

@[expose] public section

/-! # A concrete order embedding of vertical strings into all tilings -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

theorem read_line (a : Division (readDisk p)) :
    read (Picture.ofDivision (p := p) a) = asTable (line a) := by
  have same {u v : Table (readDisk p)} (h : u.layout = v.layout)
      (e : HEq u.columns v.columns) (w : HEq u.rows v.rows) : u = v := by
    cases u; cases v
    cases h; cases e; cases w; rfl
  refine same rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · apply Blocks.ext
    intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (col_product a.shape a.labels).trans a.value
  funext i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem asTable_injective : Function.Injective (asTable (x := x)) := by
  intro s t h
  obtain ⟨a,rfl⟩ := line_onto s
  obtain ⟨b,rfl⟩ := line_onto t
  have e := (read_line (p := disk x) a).trans (h.trans (read_line (p := disk x) b).symm)
  exact congrArg line (Picture.ofDivision_injective (p := disk x) (read_injective e))

theorem column_refines (a b : StringOf x) :
    Tiling.Refines (asTable a) (asTable b) ↔ ColumnRefines a b := by
  obtain ⟨s,rfl⟩ := line_onto a
  obtain ⟨t,rfl⟩ := line_onto b
  change Tiling.Refines (x := readDisk (disk x)) (asTable (line s)) (asTable (line t)) ↔ _
  erw [← read_line (p := disk x) s,← read_line (p := disk x) t,refines_iff,line_refines]
  exact Picture.refinement (p := disk x) s t

theorem columns_onto (h : Seamless x) (t : Table x) :
    ∃ a : StringOf x, asTable a = t := by
  obtain ⟨u,rfl⟩ := read_onto (p := disk x) t
  obtain ⟨a,rfl⟩ := Picture.all_columns (p := disk x) h u
  exact ⟨line a,(read_line (p := disk x) a).symm⟩

end
end WeakUnits.Cells.Plane.Tiling
