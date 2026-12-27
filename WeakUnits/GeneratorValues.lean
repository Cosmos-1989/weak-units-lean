module
public import WeakUnits.EvaluatedEndpoints

@[expose] public section

/-! # The boundary path and endpoints at a single occurrence in a comparison source -/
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
variable {Y : Pre (siteCat 2)}

variable {G K L : U.Ends → Type}

abbrev boundary := (bound 2).sk (peak 2)
abbrev Slot (a : Domain G) (w : a.terms.New) := Subtype (a.terms.before w).start

theorem on_boundary (q : Alphabet.Word (two G)) {X} (u : (siteCat 2).hom X (peak 2))
    (k : boundary.has u) : (Base G).has ((pureNerve (two G)).res u q) :=
  (on_skeleton _).mpr ⟨source_real u (peak_real _),(skeleton u (peak_real _)).mp k⟩

def rimAt (q : Alphabet.Word (two G)) {n} (g : (space (Base G) Y).obj n) :
    (space boundary Y).obj n where
  val u h := g.val _ (on_boundary q u h)
  natural u r h := (g.congr _ ((Base G).stable u (on_boundary q r h))
    ((pureNerve (two G)).comp u r q).symm).trans (g.natural u _ _)

theorem rim_move (u f : Subst G K) (q : Alphabet.Word (two G)) {n} (g : (space (Base G) Y).obj n) :
    rimAt (f.word q) (move u g) = rimAt q g := by
  apply Site.Label.ext
  intro X r h
  apply Eq.trans _ (moved u f g ((pureNerve (two G)).res r q) (on_boundary q r h))
  exact (move u g).congr _ _ (f.nerve.natural r q).symm

namespace Values
variable (v : Values U Y)

variable (a : Domain G) (f : v.Assignment G) (w : a.terms.New)

def point (q : Alphabet.Word (two G)) (j : Fin 2) : (Y.obj (peak 2)).obj 0 :=
  (v.images j).val ((Subst.rename (f j)).word q) trivial

theorem at_slot (i : Slot a w) (j : Fin 2) :
    Globes.cellEnds ((v.problem a f).globes w) (v.coreEnds a f w) i j =
      v.point f i.val j :=
  (v.images j).congr _ _ (congrArg (Subst.rename (f j)).nerve.app
    ((pureNerve (two G)).ident i.val))

theorem runs_iff (l : (space (Base G) Y).obj 1) (i : Slot a w) :
    Globes.runs ((v.problem a f).globes w) (v.coreEnds a f w) l i ↔
      Joins (evaluate Y boundary) (rimAt i.val l) (v.point f i.val 0) (v.point f i.val 1) := by
  unfold Globes.runs
  rw [v.at_slot a f w i 0,v.at_slot a f w i 1]
  rfl

end Values

end Comparison

end
end WeakUnits.Cells.Plane
