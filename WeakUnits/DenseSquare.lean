module
public import WeakUnits.DenseLabels
public import WeakUnits.SpecifiedHoms

@[expose] public section

/-! # Testing a map of complete realizations in a specified square on objects -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace DK
open Action (hom atPair pairFor pair_iff)
open Pasting (HEquiv SimpIso Homotopy Homotopic)
open Unital (outer)
open Unital.Repetition (ground)
variable {X Y T : Pre (wreath C)} (f : Transform X Y) {S : Support C}
    {a b c : (ob X).obj 0}

open Unital.Change (chosen all all_local local_cover forget)
open Realization (Local Pointwise)
variable {X Y T : Pre (theta (n+1))} (f : Transform X Y)

variable {I J : Type} {α : I → (ob (C := theta n) X).obj 0}
    {β : J → (ob (C := theta n) Y).obj 0} {u : I → J}

theorem specified {a b : (ob (C := theta n) X).obj 0}
    {c d : (ob (C := theta n) Y).obj 0} (l : sends f a = c) (r : sends f b = d) :
    Pointwise (onHom f a b) ↔ Pointwise (onHomAt f l r) := by
  cases l
  cases r
  rfl

theorem dense_square (s : ∀ i, sends f (α i) = β (u i))
    (k : CompleteSegal X) (l : CompleteSegal Y) (a : Dense α) (b : Dense β) :
    Pointwise f ↔
      (∀ j, ∃ i, (ob Y).cls (β (u i)) = (ob Y).cls (β j)) ∧
      ∀ i j, Pointwise (onHomAt f (s i) (s j)) := by
  rw [dense_criterion f α k l a]
  constructor
  · rintro ⟨d,g⟩
    refine ⟨?_,fun i j => (specified f (s i) (s j)).mp (g i j)⟩
    intro j
    obtain ⟨i,m⟩ := d (β j)
    exact ⟨i,(congrArg (ob Y).cls (s i).symm).trans m⟩
  rintro ⟨d,g⟩
  refine ⟨?_,fun i j => (specified f (s i) (s j)).mpr (g i j)⟩
  intro y
  obtain ⟨j,t⟩ := b y
  obtain ⟨i,w⟩ := d j
  exact ⟨i,(congrArg (ob Y).cls (s i)).trans (w.trans t)⟩
end DK
end
end Outer

end Positive
end WeakUnits.Theta
