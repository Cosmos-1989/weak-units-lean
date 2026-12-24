module
public import WeakUnits.RouteSignatures

@[expose] public section

/-! # Reading branch depth and the two exterior runs from the binary branch code -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {K : U.Ends → Type} {T : Type}

def bits (D : Widths U) (G : U.Ends → Type) : Code G Nat :=
  fun a => [(branches D G).onGen a.2]

def zeros : List Nat → Nat
  | [] => 0
  | n :: l => if n = 0 then zeros l + 1 else 0

def charge (l : List Nat) := zeros l + zeros l.reverse

variable (D : Widths U)

theorem map_bits (l : List (Sigma G)) :
    l.flatMap (bits D G) = l.map (fun a => (branches D G).onGen a.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,ih,bits,List.map_cons,List.singleton_append]

theorem reverse_bits (l : List (Sigma G)) :
    (l.flatMap (bits D G)).reverse = l.reverse.flatMap (bits D G) := by
  rw [map_bits,map_bits,List.map_reverse]

theorem sum_bits (l : List (Sigma G)) : (l.flatMap (bits D G)).sum = depth D l := by
  rw [map_bits]; rfl

theorem zeros_bits (l : List (Sigma G)) : zeros (l.flatMap (bits D G)) = lead D l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,lead]
    change zeros ((branches D G).onGen a.2 :: l.flatMap (bits D G)) = _
    rw [zeros,ih]

theorem charge_bits (l : List (Sigma G)) : charge (l.flatMap (bits D G)) = cost D l := by
  rw [charge,reverse_bits,zeros_bits,zeros_bits,cost]

def SameDepth (D : Widths U) (c : Code G Nat) :=
  ∀ a : Sigma G, (c a).sum = (branches D G).onGen a.2

theorem depth_sum {c : Code G Nat} (p : SameDepth D c) (l : List (Sigma G)) :
    (l.flatMap c).sum = depth D l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.sum_append,p,ih]
    exact (depth_append D [a] l).symm

theorem matched {c : Code G Nat} {f : Subst G K} (e : Computes D c f (bits D K))
    (p : Path D x l) :
    ∃ m, Path D (f.act x) m ∧ m.flatMap (bits D K) = l.flatMap c := by
  obtain ⟨i,j,h⟩ := p
  have v : reads D (bits D K) (f.act x) i j (l.flatMap c) := by
    rw [computes D c f _ e]
    exact ⟨l,h,rfl⟩
  obtain ⟨m,r,u⟩ := v
  exact ⟨m,⟨i,j,r⟩,u⟩

theorem previous {c : Code G Nat} {f : Subst G K} {m : List (Sigma K)}
    (e : Computes D c f (bits D K)) (p : Path D (f.act x) m) :
    ∃ l, Path D x l ∧ l.flatMap c = m.flatMap (bits D K) := by
  obtain ⟨i,j,h⟩ := p
  have v : reads D c x i j (m.flatMap (bits D K)) := by
    rw [← computes D c f _ e]
    exact ⟨m,h,rfl⟩
  obtain ⟨l,r,u⟩ := v
  exact ⟨l,⟨i,j,r⟩,u⟩

end Paths

end
end WeakUnits.Cells.Plane
