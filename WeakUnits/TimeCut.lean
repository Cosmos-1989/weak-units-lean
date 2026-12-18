module
public import WeakUnits.SkippedVertex
public import WeakUnits.SupportFiltration

@[expose] public section

/-! # The Segal comparison for two overlapping time intervals -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

def splitAt (A : Shape C) (t : Arrow A.len m) (i : Nat) : Part (yo (C := wreath C) A) where
  has f := (f.outer.comp t).last ≤ i ∨ i ≤ (f.outer.comp t).first
  stable f g h := h.imp
    (fun v => Nat.le_trans ((g.outer.comp t).high _ (f.outer.bound _ _)) v)
    (fun v => Nat.le_trans v ((g.outer.comp t).low _ (f.outer.bound _ _)))

theorem extremities {f : Arrow n k} (h : Support.Ordinal.Active f) (v : Arrow k m) :
    (f.comp v).first = v.first ∧ (f.comp v).last = v.last := by
  have eq {a b} (ha : a ≤ k) (hb : b ≤ k) (w : a = b) : v.atV a ha = v.atV b hb := by
    subst_vars
    rfl
  exact ⟨eq _ _ h.1,eq _ _ h.2⟩

theorem split_supported (B₀ : Support C) (t : Arrow A.len m) (i : Nat) :
    B₀.wreathSystem.Supported (splitAt A t i) := by
  intro E f h
  let g := B₀.wreathSystem.principal f
  let r := B₀.wreathSystem.embed f
  have e : g.outer.comp r.outer = f.outer :=
    congrArg Hom.outer (B₀.wreathSystem.spec f).2.2
  have w := extremities (f := g.outer) (B₀.wreathSystem.spec f).1.1 (r.outer.comp t)
  change (f.outer.comp t).last ≤ i ∨ i ≤ (f.outer.comp t).first at h
  rw [← e] at h
  exact h.imp (fun v => Nat.le_trans (Nat.le_of_eq w.2.symm) v)
    (fun v => Nat.le_trans v (Nat.le_of_eq w.1))

theorem split_region (B₀ : Support C) (t : Arrow A.len m) (h : ∃ b hb, t.atV b hb = i) :
    B₀.wreathSystem.Region (splitAt A t i) (full _) := by
  refine ⟨split_supported B₀ t i,B₀.wreathSystem.full_supported _,top _,?_⟩
  intro E f z
  let r := B₀.wreathSystem.embed f
  have g : (B₀.wreathSystem.image f).len ≤ 1 := z.1.1
  have w : r.outer.last = r.outer.first + (B₀.wreathSystem.image f).len :=
    (B₀.wreathSystem.spec f).2.1.1 _ _
  obtain ⟨b,hb,rfl⟩ := h
  have e : (splitAt A t (t.atV b hb)).has r := by
    rcases show r.outer.last ≤ b ∨ b ≤ r.outer.first by omega with l|l
    · exact .inl (t.mono _ _ _ _ l)
    exact .inr (t.mono _ _ _ _ l)
  exact (Support.Supported.iff_embed (split_supported B₀ t (t.atV b hb)) f).mpr e

theorem split_exact (k : SegalFibrant B₀.wreathSystem T) (t : Arrow A.len m)
    (h : ∃ b hb, t.atV b hb = i) :
    Exact T (splitAt A t i) (full _) :=
  (split_region B₀ t h).from_segal (cylinders_of_retracts (Moving.of_injective k.injective)) k.locality

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
