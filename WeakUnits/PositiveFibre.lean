module
public import WeakUnits.AssignedCoordinates
public import WeakUnits.PositiveLabelling

@[expose] public section

/-! # Exact realization of the selected top fibre in the coherent positive span -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj}

variable (a : U.D.Frame) {m : Nat}
noncomputable abbrev disk₄ := (topGlobe 4).obj
local notation "G" => disk₄

noncomputable def liftTop : Pasting.Map (U.Fibre a) (U.tower.span.obj G) :=
  (topRim 3).insert U.tower.project (TopPair.raise (U.pair a))

theorem top_class (s : (U.Fibre a).obj m) :
    (U.tower.span.toPi.val G).app ((U.liftTop a).app s) =
      U.D.tile (U.realize a ((U.Fibre a).quotient.app s)) :=
  ((topRim 3).component_insert U.tower.project (TopPair.raise (U.pair a)) s).trans
    (congrArg (fun v => v.val) (U.computes a ((U.Fibre a).quotient.app s))).symm

noncomputable def into : Pasting.Map (U.Fibre a) (U.bridge.obj G) where
  app s := ⟨(U.liftTop a).app s,by rw [U.top_class]; exact U.D.tile_mem _⟩
  natural u s := Subtype.ext ((U.liftTop a).natural u s)

theorem left_into (s : (U.Fibre a).obj m) :
    ((U.left.val G).app ((U.into a).app s)).val =
      U.D.tile (U.realize a ((U.Fibre a).quotient.app s)) := U.top_class a s

theorem right_into (s : (U.Fibre a).obj m) :
    (U.right.val G).app ((U.into a).app s) = s.val :=
  (topRim 3).forget_insert U.tower.project (TopPair.raise (U.pair a)) s

theorem into_one (m) : Function.Injective (@(U.into a).app m) :=
  fun {s t} e => Subtype.ext ((U.right_into a s).symm.trans
    ((congrArg (U.right.val G).app e).trans (U.right_into a t)))

def OnFrame (t : (U.bridge.obj G).obj m) : Prop :=
  ∀ e, U.D.nerve.res ((topRim 3).face e) ((U.left.val G).app t).val = U.D.change (U.D.flank a e)

theorem fibre_exact (t : (U.bridge.obj G).obj m) :
    U.OnFrame a t ↔ ∃ s, (U.into a).app s = t := by
  constructor
  · intro h
    have b := (TopPair.face_iff U.tower.map (U.pair a) ((U.left.val G).app t).val).mpr
      (fun e => (h e).trans (U.D.topPair_face U.tower.lower a e).symm)
    obtain ⟨s,l⟩ := (topRim 3).insert_onto U.tower.project (TopPair.raise (U.pair a)) t.val b
    exact ⟨s,Subtype.ext l⟩
  rintro ⟨s,rfl⟩ e
  rw [U.left_into]
  exact U.D.tile_face _ e

end Representative
end WeakUnits.Rewriting.Construction
