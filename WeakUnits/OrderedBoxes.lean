module
public import WeakUnits.ProtectedCodes

@[expose] public section

/-! # Directed precedence and exposed ports in a plane word -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

def Earlier (D : Widths U) (x : Tile G) (a b : Sigma G) :=
  ∃ l m n, Path D x (l ++ a :: (m ++ b :: n))

def ExteriorIn (D : Widths U) (x : Tile G) (a : Sigma G) :=
  ∃ l, Path D x (a :: l)

def ExteriorOut (D : Widths U) (x : Tile G) (a : Sigma G) :=
  ∃ l, Path D x (l ++ [a])

theorem earlier_left (p : Path D x (l ++ α :: m)) (h : β ∈ l) : Earlier D x β α := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  exact ⟨s,t,m,by simpa only [List.append_assoc,List.cons_append] using p⟩

theorem earlier_right (p : Path D x (l ++ α :: m)) (h : β ∈ m) : Earlier D x α β := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  exact ⟨l,s,t,p⟩

namespace Extremes
variable (s : Extremes D l)

theorem path (p : Path D x l) :
    Path D x (s.pre ++ s.initial :: (s.mid ++ s.final :: s.post)) := by
  rw [s.eqn] at p
  simpa only [List.append_assoc,List.singleton_append] using p

theorem ending (p : Path D x l) :
    Path D x ((s.pre ++ s.initial :: s.mid) ++ s.final :: s.post) := by
  rw [List.append_assoc,List.cons_append]
  exact s.path p

theorem ordered (p : Path D x l) : Earlier D x s.initial s.final :=
  ⟨_,_,_,s.path p⟩

theorem pred (p : Path D x l) (h : α ∈ s.pre) : Earlier D x α s.initial :=
  earlier_left (s.path p) h

theorem succ (p : Path D x l) (h : α ∈ s.post) : Earlier D x s.final α :=
  earlier_right (s.ending p) h

end Extremes

end Paths

end
end WeakUnits.Cells.Plane
