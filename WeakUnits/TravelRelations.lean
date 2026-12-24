module
public import WeakUnits.PureSubwords

@[expose] public section

/-! # A directed path records both port indices and the ordered word of boxes it visits -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

abbrev Travel (G : U.Ends → Type) := Nat → Nat → List (Sigma G) → Prop

def side (p q : Nat) (P Q : Travel G) : Travel G :=
  fun i j l => P i j l ∨ ∃ r s, i = p+r ∧ j = q+s ∧ Q r s l

def seq (P Q : Travel G) : Travel G :=
  fun i j l => ∃ k m n, P i k m ∧ Q k j n ∧ l = m ++ n

def Bounded (p q : Nat) (P : Travel G) := ∀ ⦃i j l⦄, P i j l → i < p ∧ j < q

variable {P Q R T : Travel G}

theorem side_assoc : side (p+r) (q+s) (side p q P Q) R = side p q P (side r s Q R) := by
  funext i j l
  apply propext
  constructor
  · rintro ((h|⟨i,j,rfl,rfl,h⟩)|⟨i,j,rfl,rfl,h⟩)
    · exact .inl h
    · exact .inr ⟨i,j,rfl,rfl,.inl h⟩
    exact .inr ⟨_,_,Nat.add_assoc _ _ _,Nat.add_assoc _ _ _,.inr ⟨i,j,rfl,rfl,h⟩⟩
  rintro (h|⟨i,j,rfl,rfl,h|⟨a,b,rfl,rfl,h⟩⟩)
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨i,j,rfl,rfl,h⟩)
  exact .inr ⟨a,b,(Nat.add_assoc _ _ _).symm,(Nat.add_assoc _ _ _).symm,h⟩

theorem seq_assoc : seq (seq P Q) R = seq P (seq Q R) := by
  funext i j l
  apply propext
  constructor
  · rintro ⟨u,_,c,⟨v,a,b,x,y,rfl⟩,z,rfl⟩
    exact ⟨v,a,b ++ c,x,⟨u,b,c,y,z,rfl⟩,List.append_assoc _ _ _⟩
  rintro ⟨u,a,_,x,⟨v,b,c,y,z,rfl⟩,rfl⟩
  exact ⟨v,a ++ b,c,⟨u,a,b,x,y,rfl⟩,z,(List.append_assoc _ _ _).symm⟩

theorem grid (u : Bounded p q P) (v : Bounded q r Q) :
    side p r (seq P Q) (seq R T) = seq (side p q P R) (side q r Q T) := by
  funext i j l
  apply propext
  constructor
  · rintro (⟨k,m,n,a,b,e⟩|⟨i,j,rfl,rfl,k,m,n,a,b,e⟩)
    · exact ⟨k,m,n,.inl a,.inl b,e⟩
    exact ⟨q+k,m,n,.inr ⟨i,k,rfl,rfl,a⟩,.inr ⟨k,j,rfl,rfl,b⟩,e⟩
  rintro ⟨k,m,n,a,b,e⟩
  rcases a with a|⟨i,t,rfl,rfl,a⟩
  · rcases b with b|⟨t,j,f,_,_⟩
    · exact .inl ⟨k,m,n,a,b,e⟩
    have := (u a).2
    omega
  rcases b with b|⟨w,j,f,rfl,b⟩
  · have := (v b).1
    omega
  obtain rfl := Nat.add_left_cancel f
  exact .inr ⟨_,_,rfl,rfl,_,m,n,a,b,e⟩

end Paths

end
end WeakUnits.Cells.Plane
