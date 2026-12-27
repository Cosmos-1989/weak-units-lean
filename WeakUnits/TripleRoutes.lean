module
public import WeakUnits.CutOutside

@[expose] public section

/-! # A complete path stays in one of the three bands -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Triple
variable {G K : U.Ends → Type} {D : Widths U}
    {x y z u v w a b c d e g : Tile G} {l r t L R P : Flank G} {i j n m : Nat}

variable {A B C F J N T : Triple G}

open Paths
variable {α β γ : Sigma G} {s q : Nat} {h : List (Sigma G)}

theorem OnRight.route (p : OnRight a r x) (v : travel D x i j h) :
    travel D a i j h ∨ (D.len a.src ≤ i ∧ D.len a.tgt ≤ j) := by
  cases p with
  | nil => exact .inl v
  | add p =>
    rw [Paths.horizontal D p] at v
    rcases v with v|⟨_,_,rfl,rfl,_⟩
    · exact .inl v
    exact .inr ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem OnLeft.route (p : OnLeft l a x) (v : travel D x i j h) :
    (i < width D (inputs l) ∧ j < width D (outputs l)) ∨
      (width D (inputs l) ≤ i ∧ width D (outputs l) ≤ j ∧ ∃ r s, travel D a r s h) := by
  cases p with
  | nil => exact .inr ⟨Nat.zero_le _,Nat.zero_le _,_,_,v⟩
  | add p =>
    rw [Paths.horizontal D p] at v
    rcases v with v|⟨_,_,rfl,rfl,k⟩
    · exact .inl (bound D _ v)
    exact .inr ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,_,_,k⟩

def incoming (D : Widths U) (A : Triple G) (i : Nat) :=
  width D (inputs A.left) ≤ i ∧ i < width D (inputs A.left) + D.len A.mid.src

def outgoing (D : Widths U) (A : Triple G) (j : Nat) :=
  width D (outputs A.left) ≤ j ∧ j < width D (outputs A.left) + D.len A.mid.tgt

theorem Total.path (p : A.Total x) (v : travel D x i j h) :
    (incoming D A i ↔ outgoing D A j) ∧ (outgoing D A j → Path D A.mid h) := by
  obtain ⟨b,l,r⟩ := p
  have a := l.in_size D
  have c := l.out_size D
  unfold incoming outgoing
  rcases r.route v with t|⟨_,_⟩
  · have := bound D b t
    rcases l.route t with u|⟨_,_,g⟩
    · exact ⟨by omega,by intro; omega⟩
    exact ⟨by omega,fun _ => g⟩
  exact ⟨by omega,by intro; omega⟩

theorem Total.through {Q : Triple K} (p : A.Total a)
    (t : Aligned A Q) (e : Vt a b c) (k : Simple c) (u : Present b α)
    (f : AtInputs D b α (width D (inputs Q.left)) (D.len Q.mid.src)) :
    AtInputs D c α (width D (inputs A.left)) (D.len A.mid.src) := by
  intro i
  have r (j : Nat) : Feeds D b α j ↔ outgoing D A j := by
    rw [outgoing,t.left,t.mid]
    exact f j
  rw [Feeds.through e k u]
  constructor
  · rintro ⟨_,_,v,h⟩
    exact (p.path v).1.mpr ((r _).mp h)
  intro h
  have g := p.in_size D
  obtain ⟨j,l,v⟩ := start D a (show i < D.len a.src by omega)
  exact ⟨_,_,v,(r j).mpr ((p.path v).1.mp h)⟩

theorem Total.prior {Q : Triple K} (p : A.Total a)
    (t : Aligned A Q) (e : Vt a b c) (k : Simple c) (u : Present a γ) (v : Present b α)
    (f : AtInputs D b α (width D (inputs Q.left)) (D.len Q.mid.src))
    (d : Earlier D c γ α) : Present A.mid γ := by
  obtain ⟨l,m,n,i,j,h⟩ := d
  have g : travel D c i j ((l ++ γ :: m) ++ α :: n) := by
    rw [List.append_assoc,List.cons_append]
    exact h
  obtain ⟨r,y,z,bh,bt,eq⟩ := at_right e k v g
  have b' : γ ∈ y := by
    have q : γ ∈ l ++ γ :: m := List.mem_append.mpr (.inr (List.mem_cons_self ..))
    rw [eq] at q
    exact (List.mem_append.mp q).resolve_right (fun d =>
      k.disjoint e u (present bt (List.mem_append.mpr (.inl d))))
  have fed := (f r).mp ⟨_,_,_,bt⟩
  rw [← t.left,← t.mid] at fed
  obtain ⟨_,_,w⟩ := (p.path bh).2 fed
  exact present w b'

end Triple

end
end WeakUnits.Cells.Plane
