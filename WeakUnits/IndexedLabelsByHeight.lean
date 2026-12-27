module
public import WeakUnits.IndexedStrictMaps

@[expose] public section

/-! # Naturality of the successive restrictions of a label on a diagram -/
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
open Cells.Native.Levels
variable {D D' D'' : J.Obj → Four.{0}} {R : Target J (siteCat 4)}

abbrev Target.at₀ (R : Target J (siteCat 4)) := R.at₁.lower

open View
namespace Labelled
variable {M : StrictAction D} {N : StrictAction D'} (l : Labelled N R)

abbrev stage₄ := l.label

def stage₃ : (maps (height₃.source N) R.at₃).obj 0 where
  val a := lab₃ (l.mark a)
  natural := by
    rintro a b (_|x) f s
    · cases s
    exact (congrArg (@(l.stage₄.val a).app (up x)) (comm₃ (N.res f) s).symm).trans
      (l.stage₄.natural f (inc₃ _ s))

theorem on₃_pull (p : Projection M N) {a x} (s : (nerve₃ (D a)).obj x) :
    ((l.pull p).stage₃.val a).app s = (l.stage₃.val a).app ((on₃ (p.val a)).app s) := by
  cases x with
  | none => cases s
  | some x =>
    exact congrArg (@(l.stage₄.val a).app (up x)) (comm₃ (p.val a) s)

def stage₂ : (maps (height₂.source N) R.at₂).obj 0 where
  val a := lab₂ (l.mark a)
  natural := by
    rintro a b (_|x) f s
    · cases s
    exact (congrArg (@(l.stage₃.val a).app (up x)) (comm₂ (N.res f) s).symm).trans
      (l.stage₃.natural f (inc₂ _ s))

theorem on₂_pull (p : Projection M N) {a x} (s : (nerve₂ (D a)).obj x) :
    ((l.pull p).stage₂.val a).app s = (l.stage₂.val a).app ((on₂ (p.val a)).app s) := by
  cases x with
  | none => cases s
  | some x =>
    refine (l.on₃_pull p (inc₂ _ s)).trans ?_
    exact congrArg (@(l.stage₃.val a).app (up x)) (comm₂ (p.val a) s)

def stage₁ : (maps (height₁.source N) R.at₁).obj 0 where
  val a := lab₁ (l.mark a)
  natural := by
    rintro a b (_|x) f s
    · cases s
    exact (congrArg (@(l.stage₂.val a).app (up x)) (comm₁ (N.res f) s).symm).trans
      (l.stage₂.natural f (inc₁ _ s))

theorem on₁_pull (p : Projection M N) {a x} (s : (nerve₁ (D a)).obj x) :
    ((l.pull p).stage₁.val a).app s = (l.stage₁.val a).app ((on₁ (p.val a)).app s) := by
  cases x with
  | none => cases s
  | some x =>
    refine (l.on₂_pull p (inc₁ _ s)).trans ?_
    exact congrArg (@(l.stage₂.val a).app (up x)) (comm₁ (p.val a) s)

def stage₀ : (maps (height₀.source N) R.at₀).obj 0 where
  val a := lab₀ (l.mark a)
  natural := by
    rintro a b (_|x) f s
    · cases s
    exact (congrArg (@(l.stage₁.val a).app (up x)) (comm₀ (N.res f) s).symm).trans
      (l.stage₁.natural f (inc₀ _ s))

theorem on₀_pull (p : Projection M N) {a x} (s : (nerve₀ (D a)).obj x) :
    ((l.pull p).stage₀.val a).app s = (l.stage₀.val a).app ((on₀ (p.val a)).app s) := by
  cases x with
  | none => cases s
  | some x =>
    refine (l.on₁_pull p (inc₀ _ s)).trans ?_
    exact congrArg (@(l.stage₁.val a).app (up x)) (comm₀ (p.val a) s)

end Labelled

end
end WeakUnits.Theta.Indexed
