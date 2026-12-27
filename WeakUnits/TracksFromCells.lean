module
public import WeakUnits.MotionEndpoints

@[expose] public section

/-! # From strict three-cell coverage to simultaneous paths on all two-words -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison


open Fold.Top
variable {X : Pre (theta 3)} {R : Pre (siteCat 3)} {q : Presents X R}
    {D : Fold.Top.Diagram q} {K : U.Ends → Type} {Q : Choices K}
    {b : Scene K (Lower.restrict R) 0}

namespace Labels
variable (F : Labels D Q b) (H : D.Deformation)

def Covers : Prop :=
  ∀ w x y (t : (Cells q).obj 0),
    (R.act (Fold.face Fold.Top.three false)).app t.val = Change.endpoints b w x y 0 →
    (R.act (Fold.face Fold.Top.three true)).app t.val = Change.endpoints b w x y 1 →
    ∃ i, Pasting.Arc.Rel (Fold.projection Fold.Top.three R) (F.cell w x y i).val t.val

variable (k : InjectiveFibrant X) (c : Fold.Complete Fold.Top.three X)

include k c in
theorem hits (p : F.Covers) (w x y) :
    Indexed.Hits (evaluate (Lower.restrict R) boundary) (Change.endpoints b w x y)
      (Change.fixing b w x) (Change.read Q (F.run H) w x y) := by
  intro z
  obtain ⟨t,s,h⟩ := Indexed.edge z
  let e := Change.endpoints b w x y
  have r : Pasting.Arc.Still (lowerEdge R) t := ⟨_,h⟩
  have l : (lowerEdge R).app (e 0) = (lowerEdge R).app (e 1) := by
    unfold e
    rw [← s 0,← s 1]
    exact r.equal 0 1
  obtain ⟨i,a,g,v⟩ := Fold.Top.covered (D.motion H) k c e l (F.cell w x y) (p w x y) z
  exact ⟨i,a,g.trans (F.read H w x y i).symm,v⟩

def tracks (k : InjectiveFibrant X) (c : Fold.Complete Fold.Top.three X) (p : F.Covers) :
    Tracks Q b := ⟨F.run H,F.start H,F.finish H,F.still H,F.hits H k c p⟩

include k c in
theorem exists_tracks (p : F.Covers) {J : Pre (siteCat 2)} (i : Transform J D.space)
    (h : ∀ w, Pasting.HEquiv (i.val w)) (u : i.thenMap D.start = i.thenMap D.finish) :
    Nonempty (Tracks Q b) := by
  obtain ⟨M⟩ := D.exists_relative i h u
  exact ⟨F.tracks M k c p⟩

end Labels

end Comparison

end
end WeakUnits.Cells.Plane
