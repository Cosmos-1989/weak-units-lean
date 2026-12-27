module
public import WeakUnits.BranchWindow

@[expose] public section

/-! # Cutting out a band of outputs with no upstream branches -/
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

theorem right_cut (h : 0 < j) (p : j ≤ D.len x.tgt) (k : ¬ toPort D x (j-1)) :
    ∃ a r, OnRight a r x ∧ D.len a.tgt = j := by
  rcases Nat.eq_or_lt_of_le p with p|p
  · exact ⟨x,none,.nil _,p.symm⟩
  rcases nearOut D x j h p with ⟨a,b,w,l⟩|t
  · exact ⟨_,_,.add w,l⟩
  exact (k t.1).elim

theorem left_cut (p : i < D.len x.tgt) (k : ¬ toPort D x i) :
    ∃ l a, OnLeft l a x ∧ width D (outputs l) = i := by
  rcases Nat.eq_zero_or_pos i with rfl|h
  · exact ⟨none,x,.nil _,rfl⟩
  rcases nearOut D x i h p with ⟨a,b,w,l⟩|t
  · exact ⟨_,_,.add w,l⟩
  exact (k t.2).elim

theorem cut (p : i+j ≤ D.len x.tgt) (h : 0 < j)
    (v : ∀ k, i ≤ k → k < i+j → ¬ toPort D x k) :
    ∃ A : Triple G, A.Total x ∧ width D (outputs A.left) = i ∧ D.len A.mid.tgt = j := by
  obtain ⟨a,r,q,t⟩ := right_cut (by omega) p (v _ (by omega) (by omega))
  have e : ¬ toPort D a i := by
    intro u
    apply v i (Nat.le_refl _) (by omega)
    cases q with
    | nil => exact u
    | add k => exact u.left k
  obtain ⟨l,b,s,f⟩ := left_cut (by omega) e
  have := s.out_size D
  exact ⟨⟨l,b,r⟩,⟨_,s,q⟩,f,show D.len b.tgt = j by omega⟩

theorem cut_for_branch {Q : Triple K} {u : Tile K}
    (e : Shield.Pair D x α β) (p : Vt a b c) (f : Subword c x)
    (s : Q.Total u) (g : u.src = b.src)
    (r : AtInputs D b α (width D (inputs Q.left)) (D.len Q.mid.src)) :
    ∃ A : Triple G, A.Total a ∧ Aligned A Q := by
  have q := s.in_size D
  have t : a.tgt = u.src := p.vertical.2.1.trans g.symm
  have bound : width D (inputs Q.left) + D.len Q.mid.src ≤ D.len a.tgt := by
    rw [t,q]
    exact Nat.le_add_right _ _
  obtain ⟨A,v,l,m⟩ := cut bound (D.pos _) (fun j i h =>
    e.no_branch_before f p ((r j).mpr ⟨i,h⟩))
  exact ⟨_,v,align v s t l m⟩

end Triple

end
end WeakUnits.Cells.Plane
