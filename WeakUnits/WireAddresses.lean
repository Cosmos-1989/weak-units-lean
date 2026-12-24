module
public import WeakUnits.ColourLifting

@[expose] public section

/-! # Distinct wire addresses and disjoint descendant sets -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {C : Type} {G K L : U.Ends → Type} {D : Widths U}
    {x y z t u v : Tile G} {a b c r s : Tile K} {i₀ i₁ o₀ o₁ h k : List C}

namespace Wiring

namespace Address
abbrev Name := List Nat
abbrev Forest := List Name
variable {a b c : Name} {l m n r s : Forest}

def Apart (a b : Name) := ¬ a <+: b ∧ ¬ b <+: a
def Separate (s : Forest) := s.Pairwise Apart
def Below (l : Forest) (a : Name) := ∃ i ∈ l, i <+: a
def Refines (l m : Forest) := ∀ a ∈ m, Below l a

theorem below_iff : Below (l ++ m) a ↔ Below l a ∨ Below m a := by
  constructor
  · rintro ⟨i,h,q⟩
    rcases List.mem_append.mp h with p|p
    · exact .inl ⟨i,p,q⟩
    exact .inr ⟨i,p,q⟩
  rintro (⟨i,h,q⟩|⟨i,h,q⟩)
  · exact ⟨i,List.mem_append.mpr (.inl h),q⟩
  exact ⟨i,List.mem_append.mpr (.inr h),q⟩

theorem Refines.down (e : Refines l m) (h : Below m a) : Below l a := by
  obtain ⟨i,p,q⟩ := h
  obtain ⟨j,u,v⟩ := e i p
  exact ⟨j,u,v.trans q⟩

theorem Refines.seq (e : Refines l m) (f : Refines m n) : Refines l n :=
  fun i h => e.down (f i h)

theorem Refines.append (e : Refines l r) (f : Refines m s) : Refines (l ++ m) (r ++ s) := by
  intro i h
  exact below_iff.mpr ((List.mem_append.mp h).imp (e i) (f i))

theorem disjoint (p : Separate (l ++ m)) (h : Below l a) (q : Below m a) : False := by
  obtain ⟨i,u,v⟩ := h
  obtain ⟨j,r,s⟩ := q
  have k := (List.pairwise_append.mp p).2.2 i u j r
  exact (List.prefix_or_prefix_of_prefix v s).elim k.1 k.2

theorem together (p : Separate (l ++ m)) (h : Separate r) (q : Separate s)
    (e : Refines l r) (f : Refines m s) : Separate (r ++ s) := by
  refine List.pairwise_append.mpr ⟨h,q,?_⟩
  intro i a j b
  exact ⟨fun v => disjoint p (e.down ⟨i,a,v⟩) (f j b),
    fun v => disjoint p (e i a) (f.down ⟨j,b,v⟩)⟩

def children (a : Name) (n : Nat) : Forest := (List.range n).map (fun j => a ++ [j])

theorem size (a : Name) (n : Nat) : (children a n).length = n := by simp [children]

theorem apart (a : Name) (n : Nat) : Separate (children a n) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro i j h
  have k : (a ++ [i]).length = (a ++ [j]).length := by simp
  have e : a ++ [i] ≠ a ++ [j] := by
    intro g
    exact h (List.cons.inj (List.append_cancel_left g)).1
  exact ⟨fun u => e (u.eq_of_length k),fun u => e (u.eq_of_length k.symm).symm⟩

theorem generated (a : Name) (l : Forest) (n : Nat) :
    Refines (a :: l) (children a n) := by
  intro j h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  exact ⟨a,.head _,List.prefix_append _ _⟩

theorem consumed (a : Name) (n : Nat) : ¬ Below (children a n) a := by
  rintro ⟨j,h,p⟩
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  have := p.length_le
  simp at this
  omega

end Address

end Wiring

end
end WeakUnits.Cells.Plane
