module
public import WeakUnits.LayerRealization
public import WeakUnits.DisplayedNames

@[expose] public section

/-! # The homs of an outer realization agree with independent choices at the next layer -/
namespace WeakUnits.Cells.Native.Tower
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
noncomputable section
variable {B : Type} {n d w : Nat} {S : Signature B d w}
    {A : Layer S} {h : d < w} {U : Tower w A.next n}

open Theta.Positive (Related)
namespace Presentation
variable {V : Tower w S n} {a : B} (P Q : Presentation V a)

theorem along {T : Pre (theta n)} (k : CompleteSegal T)
    (u : Transform (V.real a) T) (w : Pointwise u) :
    ∃ q : Transform P.obj T, Pointwise q ∧ Related (P.compare.thenMap q) u ∧
      ∀ r : Transform P.obj T, Related (P.compare.thenMap r) u → Related q r := by
  have s : Pasting.HEquiv (P.compare.into T) :=
    Entire.into_equiv P.weak k.fibrant.injective
  obtain ⟨x,e⟩ := s.onto u.plain
  rw [← Transform.plain_forget x] at e
  let q := Transform.forget x
  have h : Related (P.compare.thenMap q) u := e
  refine ⟨q,?_,h,fun r l => s.one (h.trans l.symm)⟩
  intro t
  exact Pasting.HEquiv.cancel_left (P.weak t) (Pasting.HEquiv.transport
    (Row.at_entry (a := P.compare.thenMap q) (b := u) h t).symm (w t))

theorem change :
    ∃ q : Transform P.obj Q.obj, Pointwise q ∧ Related (P.compare.thenMap q) Q.compare ∧
      ∀ r : Transform P.obj Q.obj, Related (P.compare.thenMap r) Q.compare → Related q r :=
  P.along Q.complete Q.compare Q.weak

end Presentation

namespace Recursive
variable (r : Recursive (step h A U))

def innerDisplay (b : A.Ends) : Presentation U b :=
  ⟨r.test.homTarget b,r.test.inner_complete b,r.test.homLabel b,
    Assembly.once _ _ r.test.inner_stable b⟩

theorem objects (a : B) :
    Outer.DK.Dense (C := theta n) (X := (r.present a).obj)
      (Labels.point (N := U.system) (h := h) (r.present a).label) := r.test.dense a

theorem homs (b : A.Ends) (P : Presentation U b) :
    ∃ q : Transform P.obj (r.test.homTarget b), Pointwise q ∧
      Related (P.compare.thenMap q) (r.test.compare b) ∧
      ∀ t : Transform P.obj (r.test.homTarget b),
        Related (P.compare.thenMap t) (r.test.compare b) → Related q t :=
  P.along (r.test.inner_complete b) (r.test.compare b) (r.test.comparison b)

theorem recursive_hom (b : A.Ends) :
    ∃ q : Transform (r.tail.present b).obj
        (Labels.room (N := U.system) (h := h) b (r.present b.wall).label),
      Pointwise q ∧ Related ((r.tail.present b).compare.thenMap q) (r.test.compare b) :=
  let ⟨q,e,d,_⟩ := r.homs b (r.tail.present b)
  ⟨q,e,d⟩

end Recursive

end
end WeakUnits.Cells.Native.Tower
