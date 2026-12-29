module
public import WeakUnits.BoundedInverses

@[expose] public section

/-! # The solution set condition for every presented local equivalence class -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded
open Pasting.Restriction
variable {A B : Pre C} {b : Bool}
open Positive
variable {M : Pre C → Prop} (P : Theory M)

/-- This type lives in the small universe even though weak equivalences
between arbitrary presheaves form a large class. -/
structure Solution (P : Theory M) (u : Transform A B) : Type where
  source : Bound C (Names P.generators A B false)
  target : Bound C (Names P.generators A B true)
  map : Transform source.obj target.obj
  tested : Theory.Local M map
  left : Transform A source.obj
  right : Transform B target.obj
  comm : left.thenMap map = u.thenMap right

/-- Any square from a fixed arrow to a local equivalence factors through
a member of a small family. Both new inclusions are monic. -/
theorem solution_set (u : Transform A B) (f : Transform X Y) (k : Theory.Local M f)
    (a : Transform A X) (b : Transform B Y) (e : a.thenMap f = u.thenMap b) :
    ∃ (s : Solution P u) (p : Transform s.source.obj X) (q : Transform s.target.obj Y),
      Mono p ∧ Mono q ∧ s.left.thenMap p = a ∧ s.right.thenMap q = b ∧
        s.map.thenMap q = p.thenMap f := by
  let d : Data P.generators A B X Y := ⟨a,b,f,fun x =>
    choice (inverse_exists (((P.raw_criterion f).mp k) x))⟩
  let s : Solution P u :=
    ⟨d.code false,d.code true,d.part,(P.raw_criterion d.part).mpr d.equivalence,
      d.sectionMap false,d.sectionMap true,d.inside u e⟩
  exact ⟨s,d.incl false,d.incl true,d.monic false,d.monic true,d.through false,
    d.through true,d.square⟩

end Bounded
end
end WeakUnits.Theta
