module
public import WeakUnits.TopPairAction

@[expose] public section

/-! # The comparison span with surjective lower and bijective upper projections -/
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

structure CoversAll {A V : Four.{0}} (f : StrictMap A V) : Prop extends HitsLower f where
  four : ∀ w, Function.Injective (f.four.val w) ∧ Function.Surjective (f.four.val w)

namespace Common
variable (H : Common R)

theorem segal (H : Common R) (a) : SegalFibrant (system 4) (R.obj a) :=
  ((H.presents a).degree₄ (H.complete a) (H.top a)).fibrant

end Common
namespace PairedTower
variable (p : PairedTower B) (H : Common R)

abbrev total := TopPairs.obj p.comparison H.segal
abbrev all := TopPairs.action p.comparison H.segal
abbrev both : Span B (p.all H) := TopPairs.span p.comparison H.segal

theorem projections (c : B.Comparison) (a) (j) :
    CoversAll (((p.both H).leg j).val a) where
  obj := (p.hits_lower H c.toLowerCoverage a j).obj
  one := (p.hits_lower H c.toLowerCoverage a j).one
  two := (p.hits_lower H c.toLowerCoverage a j).two
  three := (p.hits_lower H c.toLowerCoverage a j).three
  four w := TopPairs.bijective p.comparison (H.presents a).fibrant c.top c.separates w j

/-- No section of the comparison maps or compatibility of such sections
    with composition or reindexing is assumed. -/
theorem strict_span (c : B.Comparison) (H : Common R) :
    ∃ (D : J.Obj → Four.{0}) (M : StrictAction D) (P : Span B M),
      ∀ a j, CoversAll ((P.leg j).val a) :=
  let s := build B H c.middle
  ⟨s.total H,s.all H,s.both H,s.projections H c⟩

end PairedTower

end
end WeakUnits.Theta.Indexed
