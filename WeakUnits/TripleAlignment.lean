module
public import WeakUnits.TripleStacks

@[expose] public section

/-! # Alignment of corresponding bands from the two cut positions -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Triple
variable {G K : U.Ends → Type} {D : Widths U}
    {x y z u v w a b c d e g : Tile G} {l r t L R P : Flank G} {i j n m : Nat}

variable {A B C F J N T : Triple G}

structure Aligned (A : Triple G) (Q : Triple K) : Prop where
  left : outputs A.left = inputs Q.left
  mid : A.mid.tgt = Q.mid.src
  right : outputs A.right = inputs Q.right

theorem Stack.aligned (p : Stack A B C) : Aligned A B :=
  ⟨p.left.ends.2.1,p.mid.vertical.2.1,p.right.ends.2.1⟩

theorem Down.exists_band (h : outputs l = inputs r) : ∃ t, Down l r t := by
  cases l <;> cases r <;> simp only [inputs,outputs,Option.map] at h
  · exact ⟨_,.nil⟩
  · contradiction
  · contradiction
  obtain ⟨_,e⟩ := Product.down (Option.some.inj h)
  exact ⟨_,.add e⟩

theorem Aligned.has_stack (p : Aligned A B) : ∃ C, Stack A B C := by
  obtain ⟨l,h⟩ := Down.exists_band p.left
  obtain ⟨m,e⟩ := Product.down p.mid
  obtain ⟨r,k⟩ := Down.exists_band p.right
  exact ⟨⟨l,m,r⟩,h,e,k⟩

theorem align_left {p : Flank K} {a b : Tile K} (u : OnLeft l x y) (v : OnLeft p a b)
    (d : y.tgt = b.src) (e : width D (outputs l) = width D (inputs p)) :
    outputs l = inputs p ∧ x.tgt = a.src := by
  cases u with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,d⟩
    | @add a b c q => exact (Nat.ne_of_gt (D.pos a.src) e.symm).elim
  | @add a b c h =>
    cases v with
    | nil => exact (Nat.ne_of_gt (D.pos a.tgt) e).elim
    | add q =>
      have z := D.cut (d ▸ h.horizontal.2) q.horizontal.1 e
      exact ⟨congrArg some z.1,z.2⟩

theorem align_right {p : Flank K} {a b : Tile K} (u : OnRight x l y) (v : OnRight a p b)
    (d : y.tgt = b.src) (e : D.len x.tgt = D.len a.src) :
    x.tgt = a.src ∧ outputs l = inputs p := by
  cases u with
  | nil =>
    cases v with
    | nil => exact ⟨d,rfl⟩
    | add q =>
      rw [d] at e
      exact (Nat.ne_of_lt (D.short_left q.horizontal.1) e.symm).elim
  | add h =>
    cases v with
    | nil =>
      rw [← d] at e
      exact (Nat.ne_of_lt (D.short_left h.horizontal.2) e).elim
    | add q =>
      have z := D.cut (d ▸ h.horizontal.2) q.horizontal.1 e
      exact ⟨z.1,congrArg some z.2⟩

theorem align {Q : Triple K} {y : Tile K} (u : A.Total x) (v : Q.Total y)
    (d : x.tgt = y.src) (l : width D (outputs A.left) = width D (inputs Q.left))
    (m : D.len A.mid.tgt = D.len Q.mid.src) : Aligned A Q := by
  obtain ⟨_,f,g⟩ := u
  obtain ⟨_,f',g'⟩ := v
  have t := align_right (D := D) g g' d (by rw [f.out_size D,f'.in_size D,l,m])
  have r := align_left f f' t.1 l
  exact ⟨r.1,r.2,t.2⟩

theorem output_rigid (h : H a b x) (k : H c d x) (e : D.len a.tgt = D.len c.tgt) :
    a = c ∧ b = d := by
  rcases Seam.separate D h k with ⟨i,j⟩|⟨_,p,_⟩|⟨_,_,q⟩
  · exact ⟨i.symm,j.symm⟩
  · exact (Nat.ne_of_lt (D.short_left p.horizontal.2) e.symm).elim
  exact (Nat.ne_of_lt (D.short_left q.horizontal.2) e).elim

theorem OnLeft.rigid (u : OnLeft l a x) (v : OnLeft r b x)
    (e : width D (outputs l) = width D (outputs r)) : l = r ∧ a = b := by
  cases u with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,rfl⟩
    | @add a b c q => exact (Nat.ne_of_gt (D.pos a.tgt) e.symm).elim
  | @add a b c h =>
    cases v with
    | nil => exact (Nat.ne_of_gt (D.pos a.tgt) e).elim
    | add q =>
      have z := output_rigid h q e
      exact ⟨congrArg some z.1,z.2⟩

theorem OnRight.rigid (u : OnRight a l x) (v : OnRight b r x)
    (e : D.len a.tgt = D.len b.tgt) : a = b ∧ l = r := by
  cases u with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,rfl⟩
    | add q => exact (Nat.ne_of_lt (D.short_left q.horizontal.2) e.symm).elim
  | add h =>
    cases v with
    | nil => exact (Nat.ne_of_lt (D.short_left h.horizontal.2) e).elim
    | add q =>
      have z := output_rigid h q e
      exact ⟨z.1,congrArg some z.2⟩

theorem Total.rigid (u : A.Total x) (v : B.Total x)
    (e : width D (outputs A.left) = width D (outputs B.left))
    (f : D.len A.mid.tgt = D.len B.mid.tgt) : A = B := by
  obtain ⟨_,g,k⟩ := u
  obtain ⟨_,g',k'⟩ := v
  obtain ⟨rfl,r⟩ := k.rigid (D := D) k' (by rw [g.out_size D,g'.out_size D,e,f])
  have h := g.rigid g' e
  exact ext h.1 h.2 r

theorem Aligned.rigid (D : Widths U) {Q : Triple K} (p : Aligned A Q) (q : Aligned B Q)
    (u : A.Total x) (v : B.Total x) : A = B :=
  u.rigid (D := D) v (by rw [p.left,q.left]) (by rw [p.mid,q.mid])

end Triple

end
end WeakUnits.Cells.Plane
