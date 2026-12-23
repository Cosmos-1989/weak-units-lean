module
public import WeakUnits.AnchoredPathsIso
public import WeakUnits.FillerFibrations

@[expose] public section

/-! # Boundary transport identifies the space of prescribed lifts with a path space in the initial fibre -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

namespace Moving
open Arc (fibre atEnd)
open PathObject
open Track
variable (p : Map X Y) (w : Y.obj 1)

open Theta.Indexed (Extensions)
open Cylinder (const)
variable (e : Fin 2 → X.obj 0) (h : ∀ j, p.app (e j) = atEnd w j)

variable (t : KanFibration p)
include t h

theorem transported (s : (fixed p w (mark p w e h 1)).obj 0) :
    ∃ f : Map (Extensions p e w)
      (between ((start p w (mark p w e h 1)).app s) (mark p w e h 0)), HEquiv f := by
  obtain ⟨_,u⟩ := path_model (fixed_acyclic p w _ t) (start_kan p w _ t)
    (Over.kan p t _) s (mark p w e h 0)
  exact ⟨_,(HEquiv.of_trivial (iso p w e h).trivial).comp u⟩

theorem model : ∃ a : (side p w 0).obj 0,
    ∃ f : Map (Extensions p e w) (between a (mark p w e h 0)), HEquiv f := by
  obtain ⟨s⟩ := Acyclic.point (fixed_acyclic p w (mark p w e h 1) t)
  exact ⟨_,transported p w e h t s⟩

theorem lower (d : Level (n+1) (side p w 0)) : Level n (Extensions p e w) := by
  obtain ⟨a,_,v⟩ := model p w e h t
  exact Level.pull (kan (Arc.over _ _ _ h) t) (between_kan (Over.kan p t _) _ _) v (d a _)

theorem zero (d : Bar.Diagram.Base.OneType (side p w 0)) :
    Truncated (Extensions p e w) :=
  lower p w e h t (n := 0) d

theorem one (d : Level 2 (side p w 0)) :
    Bar.Diagram.Base.OneType (Extensions p e w) :=
  lower p w e h t (n := 1) d

end Moving
end WeakUnits.Pasting.Fillers
