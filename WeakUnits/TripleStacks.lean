module
public import WeakUnits.FlankingBands

@[expose] public section

/-! # Rectangular interchange for a row with two optional outer bands -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Triple
variable {G K : U.Ends → Type} {D : Widths U}
    {x y z u v w a b c d e g : Tile G} {l r t L R P : Flank G} {i j n m : Nat}

variable {A B C F J N T : Triple G}

structure Stack (A B C : Triple G) : Prop where
  left : Down A.left B.left C.left
  mid : Vt A.mid B.mid C.mid
  right : Down A.right B.right C.right

theorem ext (p : A.left = B.left) (q : A.mid = B.mid) (r : A.right = B.right) : A = B := by
  cases A; cases B; cases p; cases q; cases r; rfl

theorem Stack.unique (p : Stack A B C) (q : Stack A B F) : C = F :=
  ext (p.left.unique q.left) (p.mid.unique q.mid) (p.right.unique q.right)

theorem Down.assoc (p : Down l r t) (q : Down t L R) (k : Down r L P) : Down l P R := by
  cases p with
  | nil => cases q; cases k; exact .nil
  | add p => cases q with | add q => cases k with | add k => exact .add (p.assoc q k)

theorem Stack.assoc (p : Stack A B C) (q : Stack C F J) (k : Stack B F N) : Stack A N J :=
  ⟨p.left.assoc q.left k.left,p.mid.assoc q.mid k.mid,p.right.assoc q.right k.right⟩

theorem join_left (p : Down l r t) (q : Vt x y z) (h : OnLeft t z w) :
    ∃ a b, OnLeft l x a ∧ OnLeft r y b ∧ Vt a b w := by
  cases p with
  | nil => cases h; exact ⟨_,_,.nil _,.nil _,q⟩
  | add p =>
    cases h with
    | add h =>
      obtain ⟨_,_,i,j,k⟩ := square p q h
      exact ⟨_,_,.add i,.add j,k⟩

theorem join_right (p : Vt x y z) (q : Down l r t) (h : OnRight z t w) :
    ∃ a b, OnRight x l a ∧ OnRight y r b ∧ Vt a b w := by
  cases q with
  | nil => cases h; exact ⟨_,_,.nil _,.nil _,p⟩
  | add q =>
    cases h with
    | add h =>
      obtain ⟨_,_,i,j,k⟩ := square p q h
      exact ⟨_,_,.add i,.add j,k⟩

theorem Stack.split (p : Stack A B C) (h : C.Total z) :
    ∃ x y, A.Total x ∧ B.Total y ∧ Vt x y z := by
  obtain ⟨_,u,v⟩ := h
  obtain ⟨_,_,a,b,c⟩ := join_left p.left p.mid u
  obtain ⟨_,_,e,f,g⟩ := join_right c p.right v
  exact ⟨_,_,⟨_,a,e⟩,⟨_,b,f⟩,g⟩

theorem Stack.total (p : Stack A B C) (a : A.Total x) (b : B.Total y) (c : C.Total z) :
    Vt x y z := by
  obtain ⟨_,_,h,k,e⟩ := p.split c
  cases h.unique a
  cases k.unique b
  exact e

theorem column (e : Vt x a u) (f : Vt y b v) (h : H x y z) : ∃ w, H u v w := by
  apply Product.across
  rw [e.vertical.1,f.vertical.1]
  exact h.horizontal.1.line.2.1

theorem extend_left (p : Down l r t) (q : Vt x y z) (a : OnLeft l x w) :
    ∃ u v, OnLeft t z u ∧ Vt w v u := by
  cases p with
  | nil => cases a; exact ⟨_,_,.nil _,q⟩
  | add p =>
    cases a with
    | add a =>
      obtain ⟨_,e⟩ := column p q a
      obtain ⟨_,_,j,_,v⟩ := square p q e
      cases j.unique a
      exact ⟨_,_,.add e,v⟩

theorem extend_right (p : Vt x y z) (q : Down l r t) (a : OnRight x l w) :
    ∃ u, OnRight z t u := by
  cases q with
  | nil => exact ⟨_,.nil _⟩
  | add q =>
    cases a with
    | add a =>
      obtain ⟨_,e⟩ := column p q a
      exact ⟨_,.add e⟩

theorem Stack.from_top (p : Stack A B C) (h : A.Total x) : ∃ z, C.Total z := by
  obtain ⟨_,u,v⟩ := h
  obtain ⟨_,_,e,k⟩ := extend_left p.left p.mid u
  obtain ⟨_,l⟩ := extend_right k p.right v
  exact ⟨_,_,e,l⟩

theorem Stack.neighbor (p : Stack A B C) (h : A.Total x) : ∃ y, B.Total y := by
  obtain ⟨_,t⟩ := p.from_top h
  obtain ⟨_,_,_,q,_⟩ := p.split t
  exact ⟨_,q⟩

theorem Stack.join (p : Stack A B C) (u : A.Total x) (v : B.Total y) (e : Vt x y z) :
    C.Total z := by
  obtain ⟨_,w⟩ := p.from_top u
  cases (p.total u v w).unique e
  exact w

end Triple

end
end WeakUnits.Cells.Plane
