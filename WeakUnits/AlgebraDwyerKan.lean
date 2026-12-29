module
public import WeakUnits.LabelledPathInvariance

@[expose] public section

/-! # Dwyer–Kan equivalences tested directly on labelled hom objects and alternating triples -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

namespace Diagram
variable {D : Diagram C}
open Labels.System (Weak comp)

def FullyFaithful (f : A.Hom B) := ∀ z : Points (objects A) 1 0, At f z

def Essential (f : A.Hom B) :=
  ∀ y : Obj B, ∃ x, Equivalent B (onObj f x) y

def DK (f : A.Hom B) := Essential f ∧ FullyFaithful f

theorem weak_iff_at (f : A.Hom B) (h : Weak f) (z : Points (objects A) n 0) : At f z :=
  fun x => h.2 (cell A z x)

theorem fully_pre {f : A.Hom B} (g : B.Hom D) (h : Weak f) :
    FullyFaithful (comp f g) ↔ FullyFaithful g := by
  constructor
  · intro w z
    obtain ⟨t,e⟩ := (power_equiv (S := A.parameter) (T := B.parameter) h.1 1).onto z
    apply (at_component g e).mp
    exact fun x => HEquiv.cancel_left (weak_iff_at f h t x) (w t x)
  intro w z x
  exact (weak_iff_at f h z x).comp (w (onObj f ∘ z) x)

theorem fully_post (f : A.Hom B) {g : B.Hom D} (h : Weak g) :
    FullyFaithful (comp f g) ↔ FullyFaithful f :=
  ⟨fun w z x => HEquiv.cancel_right (weak_iff_at g h (onObj f ∘ z) x) (w z x),
    fun w z x => (w z x).comp (weak_iff_at g h (onObj f ∘ z) x)⟩

theorem essential_pre {f : A.Hom B} (g : B.Hom D) (h : Weak f) :
    Essential (comp f g) ↔ Essential g := by
  constructor
  · intro w y
    obtain ⟨x,k⟩ := w y
    exact ⟨onObj f x,k⟩
  intro w y
  obtain ⟨x,k⟩ := w y
  obtain ⟨t,l⟩ := h.1.onto x
  exact ⟨t,(equivalent_path D (congrArg (Pasting.Map.components g.base) l)
    (x := onObj g (onObj f t)) (u := onObj g x) (y := y) rfl).mpr k⟩

theorem essential_post (f : A.Hom B) {g : B.Hom D} (h : Weak g) :
    Essential (comp f g) ↔ Essential f := by
  constructor
  · intro w y
    obtain ⟨x,k⟩ := w (onObj g y)
    exact ⟨x,(Rows.Mor.Weak.related_iff ((vertex_test g).mp h).2 (onObj f x) y).mpr k⟩
  intro w y
  obtain ⟨v,l⟩ := h.1.onto y
  obtain ⟨x,k⟩ := w v
  exact ⟨x,(equivalent_path D (x := onObj g (onObj f x)) rfl l).mp
    ((induced g 0).related k)⟩

end Diagram
end
end WeakUnits.Theta.Positive.Rect.Algebra
