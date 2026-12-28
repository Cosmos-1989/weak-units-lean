module
public import WeakUnits.SmallTargetPrinciple
public import WeakUnits.EnrichedFixedArrows
public import WeakUnits.TamVertical
public import WeakUnits.KanMonos

@[expose] public section

/-! # The two conventions for vertical simplicial homotopy agree -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section
variable {m n k l : Nat} {L K M : Simp} {X Y : Space.{0} 0}

def asHom (a : Map K L) : Hom (asSpace K) (asSpace L) :=
  ⟨a.app,fun _ s x => a.natural (ordinal s) x⟩

def asMap (f : Hom X Y) : Map (axis X ()) (axis Y ()) := onAxis f ()

theorem toPath {a b : Map K L} (v : Pasting.Homotopic a b) :
    Homotopic (asHom a) (asHom b) := by
  induction v with
  | step h =>
    let u : Hom (cylinder (asSpace K)) (asSpace L) :=
      ⟨fun x => h.run x.2 (ordinal x.1),fun _ s x => h.natural (ordinal s) x.2 (ordinal x.1)⟩
    have l : evaluate u 0 = asHom _ := Hom.ext fun x => h.start x
    have r : evaluate u 1 = asHom _ := Hom.ext fun x => h.finish x
    rw [← l,← r]
    exact .edge u
  | symm _ h => exact .symm h
  | trans _ _ h k => exact .trans h k

theorem fromPath {a b : Hom X Y} (v : Homotopic a b) :
    Pasting.Homotopic (asMap a) (asMap b) := by
  induction v with
  | edge h => exact .step ⟨fun x t => h.app (Coordinates.simplex t,x),
      fun s x t => h.nat () (Coordinates.simplex s) (Coordinates.simplex t,x),
      fun _ => rfl,fun _ => rfl⟩
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h k => exact .trans h k

theorem hom_equiv {a : Map K L} (d : HEquiv a) : Invertible (asHom a) := by
  obtain ⟨b,l,r⟩ := d
  exact ⟨asHom b,(toPath l).symm,(toPath r).symm⟩

theorem map_equiv {a : Hom X Y} (d : Invertible a) : HEquiv (asMap a) := by
  obtain ⟨b,l,r⟩ := d
  exact ⟨asMap b,(fromPath l).symm,(fromPath r).symm⟩

end
end WeakUnits.Rezk.Kan.Basis
