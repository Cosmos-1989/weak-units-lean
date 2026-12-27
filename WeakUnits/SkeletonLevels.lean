module
public import WeakUnits.SkeletonCoordinates
public import WeakUnits.NaturalComparison

@[expose] public section

/-! # The four coordinate changes and the two hemispheres of a generator -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite Cells.Native.Levels
open PureSite.Term (skeletonOf on_skeleton)
variable {U : SetPre (siteCat n)} {V : SetPre (siteCat (n+1))}
    {Z : Pre (siteCat (n+1))}

open Cells Cells.Native View Collapse
open Rect (pure_globe)
namespace Coordinates

def fromMoving {P : System initial.{0} (site n)} {Q : System initial.{0} (site (n+1))}
    (f : Native.Moving (Reduction.top n).i (FaceMap.ident _) P Q)
    (e : Native.Moving.Exact f) :
    Coordinates (Diagram.pureNerve P) (Diagram.pureNerve Q) where
  inc := fun {x} => (f.atShape x.val).val PUnit.unit
  inj _ := (e _ _).1
  onto _ := (e _ _).2
  natural g s := f.natural g.val g.property ((Lower.included n).keep g.property) s

end Coordinates

abbrev topShape (n : Nat) : Augmented.Shape (region n) :=
  ⟨(topGlobe n).obj,pure_globe n _ (topGlobe n).globe⟩
abbrev Heads (n : Nat) := GlobeFaces (system (n+1)) (up (topShape n)) (peak (n+1))

structure Border (L : View n) (H : View (n+1)) where
  sides : Heads n
  coord : ∀ A, Coordinates (L.nerve A) (H.nerve A)
  natural : ∀ {A B} (f : StrictMap A B) {x : Augmented.Shape (region n)}
    (s : (L.nerve A).obj (some x)),
      (H.map f).app ((coord A).inc s) = (coord B).inc ((L.map f).app s)

abbrev border₁ : Border height₀ height₁ :=
  ⟨Fold.sides (Disks.pair 1 0),fun A => Coordinates.fromMoving (step₀ A) (exact₀ A),
    fun {_ _} f {_} s => comm₀ f s⟩

abbrev border₂ : Border height₁ height₂ :=
  ⟨Fold.sides (Disks.pair 2 1),fun A => Coordinates.fromMoving (step₁ A) (exact₁ A),
    fun {_ _} f {_} s => comm₁ f s⟩

abbrev border₃ : Border height₂ height₃ :=
  ⟨Fold.sides (Disks.pair 3 2),fun A => Coordinates.fromMoving (step₂ A) (exact₂ A),
    fun {_ _} f {_} s => comm₂ f s⟩

abbrev border₄ : Border height₃ height₄ :=
  ⟨Fold.sides (Disks.pair 4 3),fun A => Coordinates.fromMoving (step₃ A) (exact₃ A),
    fun {_ _} f {_} s => comm₃ f s⟩

namespace Border
variable {L : View n} {H : View (n+1)} (b : Border L H)

theorem detects {F : SetPre (siteCat (n+1))} {p q : Site.Label ((bound (n+1)).sk (peak (n+1))) F}
    (h : ∀ i, p.val _ ((bound _).source (b.sides.face i) (up_low _)) =
        q.val _ ((bound _).source (b.sides.face i) (up_low _))) : p = q := by
  apply Site.Label.ext
  intro x f k
  have t : ¬ (system (n+1)).active f :=
    fun a => peak_high (n+1) ((bound _).active a ((skeleton f (peak_real _)).mp k))
  obtain ⟨i,g,rfl⟩ := b.sides.cover f t
  exact (p.natural g _ ((bound _).source (b.sides.face i) (up_low _))).trans
    ((congrArg (F.res g) (h i)).trans
      (q.natural g _ ((bound _).source (b.sides.face i) (up_low _))).symm)
end Border

end
end WeakUnits.Theta.Indexed
