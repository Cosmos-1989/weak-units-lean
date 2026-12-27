module
public import WeakUnits.ObjectPairCoverage

@[expose] public section

/-! # Natural construction through degree three and projection onto both sides -/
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
open Pasting.Arc (Covers Separates Rel Joins Pairs)
open CellLevel

namespace Sides

/-- The four lower coverage tests used in constructing the comparison
    span. In the two middle dimensions these are exactly the rectangular
    conditions used for relative comparison. -/
structure LowerCoverage (B : Sides R) : Prop where
  obj : Stage₀.Covers B
  arrows : ∀ j a, at₁.CoversCells (Z := R.at₁.obj a) ((B.labelled j).stage₁.val a)
  middle : ∀ j, (B.labelled j).Covers

structure Comparison (B : Sides R) : Prop extends LowerCoverage B where
  top : ∀ j a, at₄.CoversCells (Z := R.obj a) ((B.labelled j).mark a)
  separates : ∀ j a, at₄.Distinguishes (Z := R.obj a) ((B.labelled j).mark a)

end Sides

/-- No choices of lower path occur in the statement of the coverage tests.
    Each cell is hit on its prescribed boundary. -/
structure HitsLower {A K : Four.{0}} (f : StrictMap A K) : Prop where
  obj : Function.Surjective f.obj
  one : ∀ w, Function.Surjective (f.one.val w)
  two : ∀ w, Function.Surjective (f.two.val w)
  three : ∀ w, Function.Surjective (f.three.val w)

namespace PairedTower
variable (p : PairedTower B)

theorem first_coverage (c : B.LowerCoverage) : (Stage₀.next B).CoversAt :=
  c.arrows

theorem second_coverage (c : B.LowerCoverage) : p.first.next.CoversAt :=
  fun j a => planes (c.middle j a)

theorem third_coverage (c : B.LowerCoverage) : p.second.next.CoversAt :=
  fun j a => cubes (c.middle j a)

theorem hits_lower (H : Common R) (c : B.LowerCoverage) (a) (j) :
    HitsLower (((p.span.leg j).val a)) where
  obj := Stage₀.surjective B H c.obj a j
  one w := (Stage₀.next B).surjective rims₁ w (H.presents a).lower.lower.lower.fibrant
    (first_coverage c) j
  two w := p.first.next.surjective rims₂ w (H.presents a).lower.lower.fibrant
    (p.second_coverage c) j
  three w := p.second.next.surjective rims₃ w (H.presents a).lower.fibrant
    (p.third_coverage c) j

/-- Simultaneous construction on an arbitrary small diagram. -/
theorem through_three (H : Common R) (c : B.LowerCoverage) :
    ∃ (p : PairedTower B) (w : (maps (height₃.source p.action) R.at₃).obj 1),
      (∀ j, atEnd w j = p.span.ends₃ j) ∧ ∀ a j, HitsLower ((p.span.leg j).val a) :=
  let s := build B H c.middle
  ⟨s,s.third.w,s.third.ends,s.hits_lower H c⟩

end PairedTower

end
end WeakUnits.Theta.Indexed
