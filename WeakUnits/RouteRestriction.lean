module
public import WeakUnits.FullRoutes

@[expose] public section

/-! # Tracking complete branch paths through arbitrary proper restrictions -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

theorem extend (p : Subword x y) (h : Path D x l) :
    ∃ m, Path D y m ∧ depth D l ≤ depth D m := by
  induction p generalizing l with
  | refl => exact ⟨_,h,Nat.le_refl _⟩
  | left p =>
    rcases hv p with f|f
    · exact ⟨_,(Path.horiz f).mpr (.inl h),Nat.le_refl _⟩
    obtain ⟨_,q⟩ := Path.after f h
    exact ⟨_,q,by rw [depth_append]; omega⟩
  | right p =>
    rcases hv p with f|f
    · exact ⟨_,(Path.horiz f).mpr (.inr h),Nat.le_refl _⟩
    obtain ⟨_,q⟩ := Path.before f h
    exact ⟨_,q,by rw [depth_append]; omega⟩
  | trans _ _ a b =>
    obtain ⟨_,h,u⟩ := a h
    obtain ⟨_,v,w⟩ := b h
    exact ⟨_,v,Nat.le_trans u w⟩
  | pair p q _ _ a b =>
    rcases (Path.horiz p).mp h with h|h
    · obtain ⟨_,u,v⟩ := a h
      exact ⟨_,(Path.horiz q).mpr (.inl u),v⟩
    obtain ⟨_,u,v⟩ := b h
    exact ⟨_,(Path.horiz q).mpr (.inr u),v⟩

theorem drop_suffix (p : Vt x y z) (h : Path D z l) (u : number D y = 0) (v : 0 < depth D l) :
    ∃ m, Path D x m ∧ depth D m = depth D l ∧ cost D m < cost D l := by
  obtain ⟨m,n,a,b,rfl⟩ := Path.split p h
  have e : depth D n = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans b.bound_depth (Nat.le_of_eq u))
  rw [depth_append] at v
  exact ⟨m,a,by rw [depth_append,e,Nat.add_zero],
    by rw [cost_suffix D e (by omega)]; exact Nat.lt_add_of_pos_right b.pos⟩

theorem drop_prefix (p : Vt x y z) (h : Path D z l) (u : number D x = 0) (v : 0 < depth D l) :
    ∃ m, Path D y m ∧ depth D m = depth D l ∧ cost D m < cost D l := by
  obtain ⟨m,n,a,b,rfl⟩ := Path.split p h
  have e : depth D m = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans a.bound_depth (Nat.le_of_eq u))
  rw [depth_append] at v
  exact ⟨n,b,by rw [depth_append,e,Nat.zero_add],
    by rw [cost_prefix D e (by omega)]; exact Nat.lt_add_of_pos_left a.pos⟩

end Paths

end
end WeakUnits.Cells.Plane
