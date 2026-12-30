module
public import WeakUnits.CentredOrders

@[expose] public section

/-! # Common joins at a horizontal seam or at a canonical vertical cut -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

theorem horizontal_joins (D : Widths U) (q : H y z (readDisk p)) :
    Centred (fun a b : Picture p => Nonempty (Ref a.label b.label)) := by
  let s := Classical.choice (first_seam D (s := Picture.globe p) ((Picture.globe_value p).symm ▸ q))
  let w : Picture p := ⟨_,s.large,s.label,s.enter.product_eq.symm.trans (Picture.globe_value p)⟩
  refine of_reflection (J := Picture.category p) (Picture.reflection D q) w s.visible ?_ ?_
  · exact fun {_ _} u f => sees_next f u
  exact fun x h => ⟨(s.extend h (Picture.from_globe x)).choose⟩

open Focus
theorem vertical_joins {W : Weight G} {d : Bool} (q : inside W d x) :
    Centred (fun a b : Division x => Division.le a b) := by
  let u := Classical.choice (Division.universal q (Division.one_row x))
  have h := of_reflection (J := Division.category x) (Division.reflect q) u.obj u.shows
    (fun {_ _} a f => (Classical.choice f.down).shows a)
    (fun y p => ⟨⟨u.factor y p (Classical.choice (Band.Refines.of_result x y.value))⟩⟩)
  exact h.along id (fun a => ⟨a,rfl⟩) (fun a b =>
    ⟨fun t => ⟨⟨t⟩⟩,fun ⟨f⟩ => f.down⟩)

theorem joined_at_seam (D : Widths U) (q : H y z x) :
    Centred (Tiling.Refines (x := x)) :=
  (horizontal_joins (p := disk x) D q).along (read (p := disk x)) tables (refines_iff (p := disk x))

theorem joined_at_cut {W : Weight G} {d : Bool} (h : Seamless (readDisk p))
    (q : inside W d (readDisk p)) : Centred (Tiling.Refines (x := readDisk p)) := by
  have l : Centred (fun a b : Picture p => Nonempty (Ref a.label b.label)) :=
    (vertical_joins q).along Picture.ofDivision (Picture.all_columns h)
      (fun a b => Picture.refinement a b)
  exact l.along read read_onto refines_iff

end
end WeakUnits.Cells.Plane.Tiling
