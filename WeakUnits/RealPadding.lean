module
public import WeakUnits.ShieldAgreement

@[expose] public section

/-! # The substitution in the pure free nerve and wire counts for its protected pair -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

open Theta.Positive.PureSite Native.FreeSource Native.Diagram
open Band Panel Wiring.Address

open Paths
namespace Construction
variable (p : Alphabet.Word (two G)) (M : Nat)

variable (s : Ends p)

theorem pair : Shield.Pair (widths E) (subject p) s.initial s.final :=
  Shield.pair (simple_named (separated _ p)) (best _ _).toLongest s

theorem arm (a : Sigma (Tagged G))
    (h : Shield.Arm (widths E) (subject p) s.initial s.final a) :
    unary (widths E) (Tile.symbol a.2) ∧
      (amounts p M s).inlet a = 0 ∧ (amounts p M s).outlet a = 0 :=
  ⟨(pair p s).unary_arm h,Shield.arm _ _ _ _ _ h⟩

theorem internal {a b : Sigma (Tagged G)} (h : Paths.Adjacent (widths E) (subject p) a b) :
    ((amounts p M s).outlet a = 0 ∧ (amounts p M s).inlet b = 0) ∨
    ((amounts p M s).outlet a = M ∧ (amounts p M s).inlet b = M ∧
      (amounts p M s).outlet a + (amounts p M s).inlet b = 2*M) := by
  rcases (pair p s).internal M h with ⟨l,r,_⟩|⟨l,r,_⟩
  · exact .inl ⟨l,r⟩
  exact .inr ⟨l,r,by
    change Shield.output _ _ _ _ _ _ + Shield.input _ _ _ _ _ _ = _
    rw [l,r]; omega⟩

theorem genuine (v : 2 ≤ number (widths E) (readDisk p)) :
    ¬ (letters₂ (Adjoin (Tagged G))).generated (result p M s) := by
  intro a
  have t : number (widths E) (readDisk (result p M s)) ≤ 1 := includes_few _ _ a
  rw [count] at t
  omega

theorem descend (h : Seamless (readDisk p)) (v : 2 ≤ number (widths E) (readDisk p)) :
    ∃ t : Ends p,
      Shield.Pair (widths E) (subject p) t.initial t.final ∧
      Seamless (readDisk (result p M t)) ∧
      ¬ (letters₂ (Adjoin (Tagged G))).generated (result p M t) ∧
      ∀ ⦃q⦄, Term.Factor (pureNerve (two (Adjoin (Tagged G)))) q (result p M t) →
        order (rank (widths E) (readDisk q)) (rank (widths E) (readDisk p)) := by
  obtain ⟨t⟩ := choose p h v
  exact ⟨t,pair p t,preserves p M t h,genuine p M t v,fun _ => smaller p M t h v⟩

end Construction

end Ribbon

end
end WeakUnits.Cells.Plane
