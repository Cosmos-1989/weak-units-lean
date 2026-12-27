module
public import WeakUnits.WideningBands

@[expose] public section

/-! # Horizontal products and the outer bands of an assembled row -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Triple
variable {G K : U.Ends → Type} {D : Widths U}
    {x y z u v w a b c d e g : Tile G} {l r t L R P : Flank G} {i j n m : Nat}

variable {A B C F J N T : Triple G}

theorem OnRight.prepend (p : OnRight x r b) (q : H a b c) :
    ∃ y, H a x y ∧ OnRight y r c := by
  cases p with
  | nil => exact ⟨_,q,.nil _⟩
  | add p =>
    obtain ⟨_,h,t⟩ := h_reverse p q
    exact ⟨_,h,.add t⟩

theorem OnLeft.widen (p : OnLeft l x b) (q : H a b c) :
    ∃ t, MoreLeft a l t ∧ OnLeft t x c := by
  cases p with
  | nil => exact ⟨_,.one _,.add q⟩
  | add p =>
    obtain ⟨_,h,t⟩ := h_reverse p q
    exact ⟨_,.add h,.add t⟩

theorem OnRight.widen (p : OnRight x r a) (q : H a b c) :
    ∃ t, MoreRight r b t ∧ OnRight x t c := by
  cases p with
  | nil => exact ⟨_,.one _,.add q⟩
  | add p =>
    obtain ⟨_,h,t⟩ := h_assoc p q
    exact ⟨_,.add h,.add t⟩

theorem Total.prepend (p : A.Total b) (h : H a b c) : ∃ B, AddLeft a A B ∧ B.Total c := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,q,t⟩ := r.prepend h
  obtain ⟨s,e,u⟩ := l.widen q
  exact ⟨⟨s,A.mid,A.right⟩,⟨e,rfl,rfl⟩,_,u,t⟩

theorem Total.append (p : A.Total a) (h : H a b c) : ∃ B, AddRight A b B ∧ B.Total c := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨s,e,u⟩ := r.widen h
  exact ⟨⟨A.left,A.mid,s⟩,⟨rfl,rfl,e⟩,_,l,u⟩

theorem AddLeft.total (q : AddLeft a A B) (p : A.Total b) (h : H a b c) : B.Total c := by
  obtain ⟨_,d,e⟩ := p.prepend h
  cases q.unique d
  exact e

theorem AddRight.total (q : AddRight A b B) (p : A.Total a) (h : H a b c) : B.Total c := by
  obtain ⟨_,d,e⟩ := p.append h
  cases q.unique d
  exact e

theorem OnLeft.align (p : OnLeft l x y) (q : OnLeft r x z) (h : MoreLeft a l r) :
    a.src.tgt = y.src.src := by
  cases h with
  | one =>
    cases p; cases q with | add q => exact q.horizontal.1.line.2.1
  | add h =>
    cases p with | add p => exact h.horizontal.1.line.2.1.trans p.horizontal.1.line.1.symm

theorem OnRight.align (p : OnRight x l y) (q : OnRight x r z) (h : MoreRight l a r) :
    y.src.tgt = a.src.src := by
  cases h with
  | one =>
    cases p; cases q with | add q => exact q.horizontal.1.line.2.1
  | add h =>
    cases p with | add p => exact p.horizontal.1.line.2.2.trans h.horizontal.1.line.2.1

theorem OnRight.first (h : OnRight x l y) : y.src.src = x.src.src := by
  cases h with
  | nil => rfl
  | add h => exact h.horizontal.1.line.1

theorem AddLeft.product (q : AddLeft a A B) (p : A.Total b) (h : B.Total c) : H a b c := by
  obtain ⟨_,d,e⟩ := p
  obtain ⟨_,g,k⟩ := h
  rw [q.mid] at g
  obtain ⟨u,t⟩ := Product.across (x := a) (y := b) ((d.align g q.side).trans e.first.symm)
  cases (q.total ⟨_,d,e⟩ t).unique ⟨_,q.mid.symm ▸ g,k⟩
  exact t

theorem AddRight.product (q : AddRight A b B) (p : A.Total a) (h : B.Total c) : H a b c := by
  have t : a.src.tgt = b.src.src := by
    obtain ⟨_,d,e⟩ := p
    obtain ⟨_,g,k⟩ := h
    rw [q.kept,q.mid] at g
    cases d.unique g
    exact e.align k q.side
  obtain ⟨u,r⟩ := Product.across (x := a) (y := b) t
  cases (q.total p r).unique h
  exact r

end Triple

end
end WeakUnits.Cells.Plane
