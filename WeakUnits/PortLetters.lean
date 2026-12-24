module
public import WeakUnits.ProtectedBranches

@[expose] public section

/-! # The first and last box are determined by the corresponding external port -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

theorem nonnil (p : travel D x i j l) : l ≠ [] :=
  fun e => Nat.lt_irrefl 0 (e ▸ nonempty p : 0 < ([] : List (Sigma G)).length)

theorem starts_with (p : travel D x i j l) (m : List (Sigma G)) : (l ++ m).head? = l.head? := by
  cases l with
  | nil => exact (nonnil p rfl).elim
  | cons => rfl

theorem ends_with (p : travel D x i j l) (m : List (Sigma G)) :
    (m ++ l).getLast? = l.getLast? := by
  rw [List.getLast?_append]
  cases l with
  | nil => exact (nonnil p rfl).elim
  | cons => rw [List.getLast?_cons]; rfl

theorem input_port (p : travel D x i j l) (q : travel D x i k m) : l.head? = m.head? := by
  revert i j k l m
  refine Tile.induction (F := fun x => ∀ {i j k l m}, travel D x i j l → travel D x i k m →
    l.head? = m.head?) ?_ ?_ ?_ x
  · intro w g i j k l m p q
    rw [single] at p q
    rw [p.2.2,q.2.2]
  · intro x y z t a b i j k l m p q
    rw [horizontal D t] at p q
    rcases p with p|⟨r,s,e,_,p⟩ <;> rcases q with q|⟨u,v,f,_,q⟩
    · exact a p q
    · have := (bound D x p).1; omega
    · have := (bound D x q).1; omega
    obtain rfl : r = u := by omega
    exact b p q
  intro x y z t a _ i j k l m p q
  rw [vertical D t] at p q
  obtain ⟨_,_,_,p,_,rfl⟩ := p
  obtain ⟨_,_,_,q,_,rfl⟩ := q
  rw [starts_with p,starts_with q,a p q]

theorem output_port (p : travel D x i k l) (q : travel D x j k m) : l.getLast? = m.getLast? := by
  revert i j k l m
  refine Tile.induction (F := fun x => ∀ {i j k l m}, travel D x i k l → travel D x j k m →
    l.getLast? = m.getLast?) ?_ ?_ ?_ x
  · intro w g i j k l m p q
    rw [single] at p q
    rw [p.2.2,q.2.2]
  · intro x y z t a b i j k l m p q
    rw [horizontal D t] at p q
    rcases p with p|⟨r,s,_,e,p⟩ <;> rcases q with q|⟨u,v,_,f,q⟩
    · exact a p q
    · have := (bound D x p).2; omega
    · have := (bound D x q).2; omega
    obtain rfl : s = v := by omega
    exact b p q
  intro x y z t _ b i j k l m p q
  rw [vertical D t] at p q
  obtain ⟨_,_,_,_,p,rfl⟩ := p
  obtain ⟨_,_,_,_,q,rfl⟩ := q
  rw [ends_with p,ends_with q,b p q]

end Paths

end
end WeakUnits.Cells.Plane
