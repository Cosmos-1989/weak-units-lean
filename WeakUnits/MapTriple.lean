module
public import WeakUnits.WideningProducts

@[expose] public section

/-! # Substitution preserves an assembled row and its cuts -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Triple
variable {G K : U.Ends → Type} {D : Widths U}
    {x y z u v w a b c d e g : Tile G} {l r t L R P : Flank G} {i j n m : Nat}

variable {A B C F J N T : Triple G}

variable (f : Subst G K)

def image (A : Triple G) : Triple K :=
  ⟨A.left.map f.act, f.act A.mid, A.right.map f.act⟩

theorem OnLeft.map (p : OnLeft l a b) : OnLeft (l.map f.act) (f.act a) (f.act b) := by
  cases p with
  | nil => exact .nil _
  | add h => exact .add (f.products h)

theorem OnRight.map (p : OnRight a l b) : OnRight (f.act a) (l.map f.act) (f.act b) := by
  cases p with
  | nil => exact .nil _
  | add h => exact .add (f.products h)

theorem Total.image (p : A.Total x) : (A.image f).Total (f.act x) := by
  obtain ⟨_,l,r⟩ := p
  exact ⟨_,l.map f,r.map f⟩

theorem output_map (l : Flank G) : outputs (l.map f.act) = outputs l := by cases l <;> rfl
theorem input_map (l : Flank G) : inputs (l.map f.act) = inputs l := by cases l <;> rfl

theorem Down.associate (p : Down l r t) (q : Down r L R) :
    ∃ v, Down t L v ∧ Down l R v := by
  cases p with
  | nil => cases q; exact ⟨_,.nil,.nil⟩
  | add p =>
    cases q with
    | add q =>
      obtain ⟨_,s⟩ := Product.down (p.vertical.2.2.trans q.vertical.2.1)
      exact ⟨_,.add s,.add (p.assoc s q)⟩

theorem Stack.associate (p : Stack A B C) (q : Stack B J N) :
    ∃ F, Stack C J F ∧ Stack A N F := by
  obtain ⟨l,h,i⟩ := p.left.associate q.left
  obtain ⟨m,v⟩ := Product.down (p.mid.vertical.2.2.trans q.mid.vertical.2.1)
  obtain ⟨r,k,t⟩ := p.right.associate q.right
  exact ⟨⟨l,m,r⟩,⟨h,v,k⟩,i,p.mid.assoc v q.mid,t⟩

end Triple

end
end WeakUnits.Cells.Plane
