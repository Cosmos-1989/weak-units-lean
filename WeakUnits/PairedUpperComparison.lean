module
public import WeakUnits.PairedUpperCells

@[expose] public section

/-! # The comparison follows the same strict legs through all four dimensions -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}
open CellLevel
open PureSite.Term (skeletonOf on_skeleton)
namespace TopPairs
open UpperPaths (Tests extendSpace)
variable (h : LowerPath at₄ P R) (K : ∀ a, SegalFibrant (system 4) (R.obj a))

theorem tests : Tests (vertices h K) (prescribed h K) := by
  intro a t
  obtain ⟨⟨w,x⟩,rfl⟩ := reads_four (obj h K a) t
  obtain ⟨z,s,l⟩ := test_cell h K x
  exact ⟨z,s,fun f k => Label.at_eq l _ ((bound 4).source f k)⟩

/-- A path witnessing a match on each top cell need not have been
selected naturally. Its entire space of global extensions is acyclic. -/
theorem comparison (H : Common R) :
    Pasting.Fillers.Acyclic (extendSpace (vertices h K) (prescribed h K)) :=
  UpperPaths.sufficient _ _ H.split (fun a => (H.presents a).degree₄ (H.complete a)
    (H.top a)) (fun _ t => Empty.elim t) (prescribed_ends h K) (tests h K)

theorem compare (H : Common R) :
    ∃ z : (maps (inputs h K) R).obj 1,
      (∀ j, atEnd z j = vertices h K j) ∧
      (Theta.Indexed.project (lowerInputs h K).inclusion R).app z = prescribed h K :=
  Indexed.edge (Classical.choice (Pasting.Fillers.Acyclic.point (comparison h K H)))

end TopPairs
end
end WeakUnits.Theta.Indexed
