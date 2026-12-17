module
public import WeakUnits.MarkedExtension

@[expose] public section

/-! # Mapping out of the marked construction computes the selected union of components -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting.Cylinder (const)
namespace Marks
variable {B : Collapses C} (A : Marks B X)

open Pasting (PartialMap KanObject CompleteMap)
variable {U V : Pasting.Sub K}

open Tensor

theorem relative_extension (l : Tests B T) (u : Pasting.Below U V)
    (p : PartialMap U (A.attach.maps T)) (b : PartialMap V (X.maps T))
    (e : p.post (A.inclusion.into T) = b.restr u)
    (g : ∀ {n} (s : K.obj n) (h : V.has s), (A.valid T).has (b.val s h)) :
    ∃ q : PartialMap V (A.attach.maps T), q.restr u = p ∧ q.post (A.inclusion.into T) = b := by
  have eq : (read (uncurry p)).old = (X.vary u.embed).thenMap (uncurry b) :=
    congrArg uncurry e
  obtain ⟨E,ep,eb⟩ := Data.extend l u (read (uncurry p)) (uncurry b) eq
    (fun a _ s => g s.val s.property a)
  refine ⟨curry E.assemble,uncurry_inj ?_,uncurry_inj ?_⟩
  · rw [uncurry_restr,uncurry_curry,← Data.assemble_pull,ep,recover]
  rw [uncurry_post,uncurry_curry,E.restrict,eb]

/-- The projection onto the marked mapping space solves *all* relative
simplicial lifting problems, including the empty boundary. -/
theorem test (l : Tests B T) : Pasting.TrivialFibration (A.into T) := by
  intro K U V u p b e
  obtain ⟨q,r,h⟩ := A.relative_extension l u p (b.post (A.valid T).incl)
    (congrArg (fun c => Pasting.PartialMap.post c (A.valid T).incl) e)
    (fun s v => (b.val s v).property)
  exact ⟨q,r,PartialMap.ext fun s v => Subtype.ext (Pasting.val_eq h s v)⟩

end Marks
end WeakUnits.Theta
