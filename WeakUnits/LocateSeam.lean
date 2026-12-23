module
public import WeakUnits.PanelDuplication

@[expose] public section

/-! # Locating a horizontal factorization in a labelled pure diagram -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Insertion
variable {i : Fin X.outer.len}

variable (D : Widths U) (s : Label G X) (k : Nat)

def Inside :=
  ∃ j : Fin X.outer.len, ∃ r v, H r v (result (X.slot j) (row s j)) ∧
    coord D s j.val (Nat.le_of_lt j.isLt) + D.len r.src = k

variable {s k} {a b : Tile G}

theorem locate_prefix (l : Nat) (w : l < X.outer.len)
    (p : H a b (slice s (Nat.zero_lt_succ l) w)) :
    Sees D (D.len a.src) s ∨ Inside D s (D.len a.src) := by
  induction l generalizing a b with
  | zero =>
    rw [one s ⟨0,w⟩] at p
    exact .inr ⟨⟨0,w⟩,a,b,p,Nat.zero_add _⟩
  | succ l ih =>
    have q := interval s (Nat.zero_lt_succ l) (Nat.lt_succ_self (l+1)) w
    rw [one s ⟨l+1,w⟩] at q
    rcases Seam.separate D q p with ⟨rfl,_⟩|⟨_,e,_⟩|⟨c,e,j⟩
    · exact .inl ⟨l+1,Nat.le_of_lt w,at_pos D s (Nat.zero_lt_succ l) _⟩
    · exact ih _ e
    · refine .inr ⟨⟨l+1,w⟩,_,_,e,?_⟩
      exact (congrArg (· + D.len c.src) (at_pos D s (Nat.zero_lt_succ l)
        (Nat.le_of_lt w))).trans (D.add j.horizontal.1).symm

theorem locate (p : H a b (product s)) :
    Sees D (D.len a.src) s ∨ Inside D s (D.len a.src) := by
  have e (m : Nat) (g : 0 < m) (w : m ≤ X.outer.len) (k : m = X.outer.len) :
      slice s g w = product s := by subst m; exact total_eq _
  have h := X.positive
  have q : X.outer.len-1+1 = X.outer.len := by omega
  have w : X.outer.len-1 < X.outer.len := by omega
  rw [← e _ (Nat.zero_lt_succ _) w q] at p
  exact locate_prefix D _ w p

theorem insert (p : Inside D s k) :
    ∃ i, ∃ t : Label G (double X i), collapse t = s ∧
      coord D t (i.val+1) (Nat.le_succ_of_le i.isLt) = k := by
  obtain ⟨i,r,v,z,e⟩ := p
  obtain ⟨x,y,a,b,_⟩ := complete_split D (X.slot i).positive z
  obtain ⟨t,u,g,_⟩ := split_at (N := vertical G) (X := X.outer) (h := by decide) (i := i)
    (s := s) a
  refine ⟨i,t,u,?_⟩
  have j : collapse (X := X) (i := i) (G := G) t = s := u
  have d : width D (X.slot i).positive x = D.len r.src := by
    have d := congrArg (fun a : Tile G => D.len a.src) b
    exact d
  have l := half_coord (X := X) (i := i) (G := G) D t
  rw [j,g,d] at l
  exact l.trans e

end Panel

end
end WeakUnits.Cells.Plane
