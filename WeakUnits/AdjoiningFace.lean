module
public import WeakUnits.PaddedDeletion

@[expose] public section

/-! # Adjoining a single deleted face in a lifting problem -/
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

def attach {r : Hom E A} (h : Omit r j)
    (U : Part (yo (C := wreath C) A)) (V : Part (yo (C := wreath C) E))
    (c : ∀ {D} (v : Hom D E), U.has (mul v r) ↔ V.has v) :
    Attachment U (U.union (face A j)) (fun _ : Unit => yo (C := wreath C) E) (fun _ => V) where
  atCell _ := ⟨fun v => mul v r,fun f v => Theta.assoc f v r⟩
  old := U.left _
  land _ g := .inr (fun a ha => h.out _ (g.outer.bound a ha))
  boundary _ g := c g
  cover := by
    intro D f g l
    obtain ⟨v,w⟩ := h.cover f (Or.resolve_left g l)
    exact ⟨(),v,w⟩
  separate := by
    rintro D ⟨⟩ ⟨⟩ f g _ _ e
    exact congrArg (fun v => (⟨(),v⟩ : Σ _ : Unit, Hom D E)) (h.mono e)

theorem face_step {r : Hom E A} (h : Omit r j) {t : Arrow A.len m} (e : j ≤ A.len) (d : J j)
    (b : Exact T (portion E (r.outer.comp t) i (traced r.outer J)) (full _)) :
    Exact T (portion A t i (without J j)) (portion A t i J) := by
  rw [← add_face (t := t) (i := i) e d]
  exact (attach h _ _ (fun f => preimage h f _)).exact fun _ => b

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
