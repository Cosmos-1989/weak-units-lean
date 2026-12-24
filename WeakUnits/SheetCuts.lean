module
public import WeakUnits.UnarySheets

@[expose] public section

/-! # Vertical and horizontal cuts of labelled unary rectangles -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

namespace Sheet
variable {A : Nat → Ink K} {k : Nat}

theorem stack (p : Sheet A i u j m x) (q : Sheet A i u (j+m) n y) (r : Vt x y z) :
    Sheet A i u j (m+n) z := by
  induction q generalizing z with
  | one h => exact .snoc p h r
  | snoc _ s t ih =>
    obtain ⟨_,h,k⟩ := v_reverse t r
    rw [Nat.add_assoc] at s
    exact .snoc (ih h) s k

theorem vertical (p : Sheet A i u j (m+n) z) (a : 0 < m) (b : 0 < n) :
    ∃ x y, Sheet A i u j m x ∧ Sheet A i u (j+m) n y ∧ Vt x y z := by
  obtain ⟨x,f⟩ := exists_sheet A i u j a
  obtain ⟨y,g⟩ := exists_sheet A i u (j+m) b
  obtain ⟨_,r⟩ := Product.down (f.tgt.trans g.src.symm)
  exact ⟨x,y,f,g,unique (stack f g r) p ▸ r⟩

theorem horizontal (p : Sheet A i w j n z) (h : H u v w) :
    ∃ x y, Sheet A i u j n x ∧ Sheet A (i + (widths E).len u) v j n y ∧ H x y z := by
  induction p with
  | one r =>
    obtain ⟨_,_,a,b,c⟩ := r.split h
    exact ⟨_,_,.one a,.one b,c⟩
  | snoc _ s t ih =>
    obtain ⟨_,_,a,b,c⟩ := ih
    obtain ⟨_,_,d,e,f⟩ := s.split h
    obtain ⟨_,_,l,r,g⟩ := square_back c f t (a.tgt.trans d.src.symm) (b.tgt.trans e.src.symm)
    exact ⟨_,_,.snoc a d l,.snoc b e r,g⟩

theorem join (p : Sheet A i u j n x) (q : Sheet A (i + (widths E).len u) v j n y)
    (a : H u v w) (b : H x y z) : Sheet A i w j n z := by
  obtain ⟨_,r⟩ := exists_sheet A i w j p.pos
  obtain ⟨_,_,d,e,f⟩ := r.horizontal a
  cases p.unique d
  cases q.unique e
  exact f.unique b ▸ r

end Sheet

end Ribbon

end
end WeakUnits.Cells.Plane
