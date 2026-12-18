module
public import WeakUnits.TimeCut

@[expose] public section

/-! # Intersecting a collection of deleted faces with one new face -/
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

def faces (A : Shape C) (J : Nat → Prop) : Part (yo (C := wreath C) A) where
  has f := ∃ j, j ≤ A.len ∧ J j ∧ misses f.outer j
  stable f _ h := by
    obtain ⟨j,e,t,h⟩ := h
    exact ⟨j,e,t,fun a l => h _ (f.outer.bound a l)⟩

def portion (A : Shape C) (t : Arrow A.len m) (i : Nat) (J : Nat → Prop) :=
  (splitAt A t i).union (faces A J)

def face (A : Shape C) (j : Nat) : Part (yo (C := wreath C) A) where
  has f := misses f.outer j
  stable f _ h a l := h _ (f.outer.bound a l)

def without (J : Nat → Prop) (j : Nat) (a : Nat) := J a ∧ a ≠ j

theorem add_face {t : Arrow A.len m} (e : j ≤ A.len) (d : J j) :
    (portion A t i (without J j)).union (face A j) = portion A t i J := by
  apply Part.ext
  intro E f
  constructor
  · rintro ((h|⟨l,v,w,r⟩)|b)
    · exact .inl h
    · exact .inr ⟨l,v,w.1,r⟩
    exact .inr ⟨j,e,d,b⟩
  rintro (h|⟨a,v,w,r⟩)
  · exact .inl (.inl h)
  by_cases b : a = j
  · exact .inr (b ▸ r)
  exact .inl (.inr ⟨a,v,⟨w,b⟩,r⟩)

structure Omit (r : Hom E A) (j : Nat) : Prop where
  strict : Increasing r.outer
  out : misses r.outer j
  full : ∀ a, a ≤ A.len → a ≠ j → ∃ b h, r.outer.atV b h = a
  mono : ∀ {R} {f g : Hom R E}, mul f r = mul g r → f = g
  cover : ∀ {R} (f : Hom R A), misses f.outer j → ∃ g, mul g r = f

theorem preimage {r : Hom E A} (h : Omit r j) (f : Hom D E) (t : Arrow A.len m) :
    (portion A t i (without J j)).has (mul f r) ↔
      (portion E (r.outer.comp t) i (traced r.outer J)).has f := by
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨a,u,⟨w,v⟩,z⟩
    obtain ⟨b,g,rfl⟩ := h.full a u v
    exact ⟨b,g,⟨g,w⟩,(miss_comp h.strict g).mp z⟩
  rintro ⟨b,g,⟨_,w⟩,z⟩
  exact ⟨_,r.outer.bound b g,⟨w,h.out _ _⟩,(miss_comp h.strict g).mpr z⟩

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
