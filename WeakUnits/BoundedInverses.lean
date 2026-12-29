module
public import WeakUnits.SupportedTrees
public import WeakUnits.BoundedSquare

@[expose] public section

/-! # The pointwise inverse and both homotopies restrict to the bounded subarrow -/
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
namespace Data
variable (d : Data J A B X Y)
theorem tracks (x : C.Obj) : Tracks ((d.emb false).val x) ((d.emb true).val x)
    ((SmallObject.map J d.arrow).val x) ((SmallObject.map J d.part).val x) := by
  have e := (SmallObject.map_seq J d.part (d.incl true)).symm.trans
    ((congrArg (SmallObject.map J) d.square).trans
      (SmallObject.map_seq J (d.incl false) d.arrow))
  exact fun {_} t => apply_eq e t

theorem equivalence : Positive.Theory.Pointwise (SmallObject.map J d.part) := by
  intro x
  refine (d.witness x).restrict (SmallObject.map_mono J (d.monic false) x)
    (SmallObject.map_mono J (d.monic true) x) (d.tracks x) ?_ ?_ ?_
  · intro n t
    exact d.reflect_tree (b := false) (d.back (r := ((d.emb true).val x).app t) (d.preserved t))
  · intro s n t u
    exact d.reflect_tree (b := false)
      (d.left (r := ((d.emb false).val x).app t) (d.preserved t) s u)
  intro s n t u
  exact d.reflect_tree (b := true)
    (d.right (r := ((d.emb true).val x).app t) (d.preserved t) s u)

end Data
end Bounded
end
end WeakUnits.Theta
