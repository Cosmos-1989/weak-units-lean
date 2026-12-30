module
public import WeakUnits.StrictTopComparison

@[expose] public section

/-! # Lifting an arbitrary internal factorization at its actual object endpoints -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting (Axis)
variable {a b c : (cells 3 3).obj P.T}

variable {i j : P.C.graph.Obj}

theorem split (z : P.C.Top i j) (h : axis₂ 0 P.T a b (P.pack₃ z)) :
    ∃ x y : P.C.Top i j, ∃ e : P.C.dst x = P.C.src y,
      P.pack₃ x = a ∧ P.pack₃ y = b ∧ P.C.sequence x y e = z := by
  obtain ⟨u,v,e,w⟩ := P.top_iff.mp h
  have m := w.trans (P.read_pack₃ z).1
  have l := v.trans (P.read_pack₃ z).2.1
  have k := z.property
  rw [← m] at k
  obtain ⟨s,t⟩ := (P.C.top_factors e).mp k
  let x : P.C.Top i j := ⟨(P.top a).val,s⟩
  let y : P.C.Top i j := ⟨(P.top b).val,t⟩
  exact ⟨x,y,Subtype.ext e,
    (P.same_volume _ _).mpr ⟨(P.read_pack₃ x).2.1.trans l.symm,(P.read_pack₃ x).1⟩,
    (P.same_volume _ _).mpr ⟨(P.read_pack₃ y).2.1.trans (l.symm.trans u),(P.read_pack₃ y).1⟩,
    Subtype.ext m⟩

/-- A nonempty list of genuine internal factors multiplied in
the top direction of the iterated enrichment. -/
inductive Factorization (P : Internal.Computad) :
    List ((cells 3 3).obj P.T) → (cells 3 3).obj P.T → Prop
  | one {a : (cells 3 3).obj P.T} : ¬ Old 3 P.k a → Factorization P [a] a
  | more {a b c : (cells 3 3).obj P.T} {l : List ((cells 3 3).obj P.T)} : ¬ Old 3 P.k a → Factorization P l b →
      axis₂ 0 P.T a b c → Factorization P (a::l) c

theorem internalize {l : List (P.C.Top i j)} {z : P.C.Top i j} (h : P.C.TopString l z) :
    P.Factorization (l.map P.pack₃) (P.pack₃ z) := by
  induction h with
  | one g => exact .one ((P.pack_positive _).mpr g)
  | more e g _ ih =>
    exact .more ((P.pack_positive _).mpr g) ih
      ((P.packed_iff _ _ _).mpr ⟨congrArg Subtype.val e,rfl⟩)

theorem recover {l : List ((cells 3 3).obj P.T)} (v : P.Factorization l c)
    (z : P.C.Top i j) (e : P.pack₃ z = c) :
    ∃ k, P.C.TopString k z ∧ k.map P.pack₃ = l := by
  induction v generalizing z with
  | one g => exact ⟨[z],.one ((P.pack_positive _).mp (e.symm ▸ g)),congrArg (fun t => [t]) e⟩
  | @more a b c l g _ h ih =>
    obtain ⟨x,y,m,s,t,r⟩ := P.split z (e.symm ▸ h)
    obtain ⟨k,w,rfl⟩ := ih y t
    subst z
    exact ⟨x::k,.more m ((P.pack_positive _).mp (s.symm ▸ g)) w,
      congrArg (fun f => f::k.map P.pack₃) s⟩

theorem factors_iff (l : List ((cells 3 3).obj P.T)) :
    P.Factorization l a ↔ ∃ k, P.C.TopString k (P.top a) ∧ k.map P.pack₃ = l :=
  ⟨fun h => P.recover h _ (P.pack₃_read a),by
    rintro ⟨k,h,rfl⟩
    exact Eq.mp (congrArg (P.Factorization (k.map P.pack₃)) (P.pack₃_read a)) (P.internalize h)⟩

end
end WeakUnits.StrictTower.Globes.Internal.Computad
