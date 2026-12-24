module
public import WeakUnits.RouteRestriction

@[expose] public section

/-! # Restriction with all branches retained can only shorten the exterior runs -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

theorem trim (p : Subword x y) (e : number D x = number D y)
    (h : Path D y l) (r : 0 < depth D l) :
    ∃ m, Path D x m ∧ depth D m = depth D l ∧ cost D m ≤ cost D l := by
  induction p generalizing l with
  | refl => exact ⟨_,h,rfl,Nat.le_refl _⟩
  | @left i x y z p =>
    rw [number_add D p] at e
    have u : number D y = 0 := by omega
    rcases hv p with f|f
    · rcases (Path.horiz f).mp h with h|h
      · exact ⟨_,h,rfl,Nat.le_refl _⟩
      have := h.bound_depth
      omega
    obtain ⟨_,a,b,c⟩ := drop_suffix f h u r
    exact ⟨_,a,b,Nat.le_of_lt c⟩
  | @right i x y z p =>
    rw [number_add D p] at e
    have u : number D x = 0 := by omega
    rcases hv p with f|f
    · rcases (Path.horiz f).mp h with h|h
      · have := h.bound_depth
        omega
      exact ⟨_,h,rfl,Nat.le_refl _⟩
    obtain ⟨_,a,b,c⟩ := drop_prefix f h u r
    exact ⟨_,a,b,Nat.le_of_lt c⟩
  | trans p q a b =>
    have u := p.nonincrease (branches D G)
    have v := q.nonincrease (branches D G)
    unfold number at e
    obtain ⟨_,t,d,k⟩ := b (by unfold number; omega) h r
    obtain ⟨_,z,m,n⟩ := a (by unfold number; omega) t (by omega)
    exact ⟨_,z,m.trans d,Nat.le_trans n k⟩
  | pair p q f g a b =>
    have u := f.nonincrease (branches D G)
    have v := g.nonincrease (branches D G)
    rw [number_add D p,number_add D q] at e
    unfold number at e
    rcases (Path.horiz q).mp h with h|h
    · obtain ⟨_,t,d,k⟩ := a (by unfold number; omega) h r
      exact ⟨_,(Path.horiz p).mpr (.inl t),d,k⟩
    obtain ⟨_,t,d,k⟩ := b (by unfold number; omega) h r
    exact ⟨_,(Path.horiz p).mpr (.inr t),d,k⟩

theorem trim_strict (p : Subword x y) (e : number D x = number D y)
    (h : Path D y l) (r : 0 < depth D l) (q : Panel.Seamless y) (n : x ≠ y) :
    ∃ m, Path D x m ∧ depth D m = depth D l ∧ cost D m < cost D l := by
  obtain ⟨a,b,w,k⟩ := (p.decompose q).resolve_left n
  rw [number_add D w] at e
  rcases k with u|u
  · have v : number D x ≤ number D a := u.nonincrease _
    obtain ⟨_,t,d,k⟩ := drop_suffix w h (by omega) r
    obtain ⟨_,f,g,j⟩ := trim u (by omega) t (by omega)
    exact ⟨_,f,g.trans d,Nat.lt_of_le_of_lt j k⟩
  have v : number D x ≤ number D b := u.nonincrease _
  obtain ⟨_,t,d,k⟩ := drop_prefix w h (by omega) r
  obtain ⟨_,f,g,j⟩ := trim u (by omega) t (by omega)
  exact ⟨_,f,g.trans d,Nat.lt_of_le_of_lt j k⟩

end Paths

end
end WeakUnits.Cells.Plane
