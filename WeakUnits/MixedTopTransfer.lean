module
public import WeakUnits.MixedHomClosure

@[expose] public section

/-! # Preserving and reflecting the top hom condition through each diagonal -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}
open Pasting (Arrow Map)

open Ran (identical)
variable {A B : Pre (shape n r)}

theorem bounded_iff (h : CSS n r A) (k : CSS n r B) (p : Transform A B)
    (w : ∀ t, HEquiv (p.val t)) : Bounded n r A ↔ Bounded n r B := by
  induction r with
  | zero =>
    exact ⟨fun g => ((Multi.truncated n).stable ⟨h,g⟩ k p w).2,
      fun g => Multi.Top.reflect h k p w g⟩
  | succ r ih =>
    constructor
    · intro l z
      obtain ⟨u,f,v⟩ := Tuples.all_fibres (identical (Wide.all (shape n r))) (X := A)
        p h.1 k.fibrant w z
      exact (ih (h.homs u) (k.homs z) f v).mp (l u)
    intro l z
    exact (ih (h.homs z) (k.homs _) (Tuple.induced p z)
      (Tuple.induced_equiv p h.fibrant k.fibrant w z)).mpr (l _)

theorem step_iff {X : Pre (shape (n+1) r)} {Y : Pre (shape n (r+1))}
    (h : CSS (n+1) r X) (k : CSS n (r+1) Y) (p : Transform (restrict X) Y)
    (w : ∀ t, HEquiv (p.val t)) : Bounded (n+1) r X ↔ Bounded n (r+1) Y := by
  induction r with
  | zero =>
    have g : CompleteSegal (n := n+1) X := h
    let I := identical (Wide.all (theta n))
    constructor
    · intro u z
      obtain ⟨a,b,f,v⟩ := Tuple.all_pairs I (X := X) p h.fibrant k.fibrant w z
      exact (bounded_iff (n := n) (r := 0) (g.hom a b) (k.homs z) f v).mp
        (Multi.Top.homs g u a b)
    intro u
    apply (Multi.top_iff g).mpr
    intro a b
    exact (bounded_iff (n := n) (r := 0) (g.hom a b) (k.homs _)
      (Tuple.compareHom I p a b) (Tuple.compare_equiv I p a b h.fibrant k.fibrant w)).mpr (u _)
  | succ r ih =>
    let F := diagonal n r
    constructor
    · intro u z
      obtain ⟨b,f,v⟩ := Tuples.all_fibres F (X := X) p h.1 k.fibrant w z
      exact (ih (h.homs b) (k.homs z) f v).mp (u b)
    intro u z
    exact (ih (h.homs z) (k.homs _) (Tuples.compare F p z)
      (Tuples.on_fibres F p h.fibrant k.fibrant w z)).mpr (u _)

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
