module
public import WeakUnits.LeastRefinements

@[expose] public section

/-! # Single-column and many-column tables detected by actual cuts -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

theorem width_one (h : Seamless x) (a : Table x) : a.layout.width = 1 := by
  have e := a.layout.positive
  apply Nat.le_antisymm _ e
  apply Nat.le_of_not_gt
  intro k
  have g := a.columns.split Nat.zero_lt_one k (Nat.le_refl _)
  exact h (a.whole ▸ (show H _ _ (a.columns.all a.layout.positive) from g))

theorem wide (D : Widths U) (q : H y z x) :
    ∃ a : Table x, 1 < a.layout.width := by
  let p := disk x
  have b : product (Picture.globe p) = x := Picture.globe_value p
  have e : H y z (product (Picture.globe p)) := b.symm ▸ q
  let s := Classical.choice (first_seam D e)
  let a : Picture p := ⟨_,s.large,s.label,s.enter.product_eq.symm.trans b⟩
  refine ⟨read a,?_⟩
  obtain ⟨j,w,v⟩ := s.visible
  have lo : 0 < j := Panel.reflect D s.label (a := Nat.zero_le _) (b := w)
    (by rw [Panel.zero,v]; exact D.pos _)
  have hi : j < s.shape.outer.len := Panel.reflect D s.label (a := w) (b := Nat.le_refl _)
    (by rw [v,last_coord,s.enter.product_eq.symm,b]; exact D.short_left q.horizontal.1)
  exact Nat.lt_of_le_of_lt lo hi

theorem one_column_iff (D : Widths U) (x : Tile G) :
    (∀ a : Table x, a.layout.width = 1) ↔ ∀ a b, ¬ H a b x := by
  constructor
  · intro h y z q
    obtain ⟨t,k⟩ := wide D q
    exact Nat.ne_of_gt k (h t)
  exact fun h => width_one (fun {a b} => h a b)

theorem small_joins (D : Widths U) (x : Tile G)
    (a : ¬ ∃ g : G x.wall, includeGen U.next g = x.val) (v : number D x ≤ 1) :
    Centred (Tiling.Refines (x := x)) := by
  by_cases h : Seamless x
  · have j : 1 < Band.area x := by
      have u := Band.area_pos x
      have t : Band.area x ≠ 1 := fun q => a ((Arity.one x.val).mp q)
      omega
    obtain ⟨_,_,e⟩ := Focus.small D h v j
    exact joined_at_cut (p := disk x) h e
  apply Classical.byContradiction
  exact fun k => h (fun _ _ q => k (joined_at_seam D q))

end
end WeakUnits.Cells.Plane.Tiling
