module
public import WeakUnits.AdjoinUnary

@[expose] public section

/-! # First and last branches of a path containing at least two -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

variable {α β γ δ : Sigma G}

def branch (a : Sigma G) := (branches D G).onGen a.2 = 1

theorem dichotomy (a : Sigma G) : (branches D G).onGen a.2 = 0 ∨ branch D a := by
  dsimp only [branch,branches]
  split <;> simp

theorem begin_at (p : 0 < depth D l) :
    ∃ m a n, l = m ++ a :: n ∧ depth D m = 0 ∧ branch D a := by
  induction l with
  | nil => exact (Nat.lt_irrefl 0 p).elim
  | cons a l ih =>
    rcases dichotomy D a with e|e
    · have k : depth D (a :: l) = (branches D G).onGen a.2 + depth D l :=
        depth_append D [a] l
      obtain ⟨m,b,n,rfl,f,g⟩ := ih (by omega)
      exact ⟨a :: m,b,n,rfl,show (branches D G).onGen a.2 + depth D m = 0 from by rw [e,f],g⟩
    exact ⟨[],a,l,rfl,rfl,e⟩

theorem end_at (p : 0 < depth D l) :
    ∃ m a n, l = (m ++ [a]) ++ n ∧ depth D n = 0 ∧ branch D a := by
  obtain ⟨m,a,n,r,h,k⟩ := begin_at D (l := l.reverse) (by rw [depth_reverse]; exact p)
  refine ⟨n.reverse,a,m.reverse,?_,(depth_reverse D _).trans h,k⟩
  have t := congrArg List.reverse r
  simpa only [List.reverse_reverse,List.reverse_append,List.reverse_cons] using t

structure Extremes (l : List (Sigma G)) where
  pre : List (Sigma G)
  initial : Sigma G
  mid : List (Sigma G)
  final : Sigma G
  post : List (Sigma G)
  eqn : l = pre ++ initial :: ((mid ++ [final]) ++ post)
  before : depth D pre = 0
  after : depth D post = 0
  left : branch D initial
  right : branch D final

theorem extremes (h : 2 ≤ depth D l) : Nonempty (Extremes D l) := by
  obtain ⟨m,a,n,rfl,w,b⟩ := begin_at D (Nat.lt_of_lt_of_le (by decide) h)
  have t : depth D (a :: n) = 1 + depth D n :=
    (depth_append D [a] n).trans (congrArg (· + depth D n) b)
  rw [depth_append,w,t] at h
  obtain ⟨u,c,v,rfl,f,g⟩ := end_at D (l := n) (by omega)
  exact ⟨⟨m,a,u,c,v,rfl,w,f,b,g⟩⟩

end Paths

end
end WeakUnits.Cells.Plane
