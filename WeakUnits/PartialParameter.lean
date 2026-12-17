module
public import WeakUnits.TrackComponents

@[expose] public section

/-! # Total maps on simplicial subobjects and their products with the interval -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

def Sub.toSimp (U : Sub K) := U.space.asSimp

def Sub.incl (U : Sub K) : Map U.toSimp K :=
  ⟨fun t => t.val,fun _ _ => rfl⟩

def Below.embed (u : Below U V) : Map U.toSimp V.toSimp :=
  ⟨fun t => ⟨t.val,u _ t.property⟩,fun _ _ => rfl⟩

def PartialMap.asMap (p : PartialMap U X) : Map U.toSimp X :=
  ⟨fun t => p.val t.val t.property,fun u t => p.natural u t.val t.property⟩

def Map.onSub (p : Map U.toSimp X) : PartialMap U X :=
  ⟨fun t h => p.app ⟨t,h⟩,fun u t h => p.natural u ⟨t,h⟩⟩

def PartialMap.asTrack (p : PartialMap (Track.line U) X) :
    Map (times U.toSimp (simplex 1)) X :=
  ⟨fun t => p.val (t.1.val,t.2) t.1.property,fun u t => p.natural u (t.1.val,t.2) t.1.property⟩

def Map.onTrack (p : Map (times U.toSimp (simplex 1)) X) : PartialMap (Track.line U) X :=
  ⟨fun t h => p.app (⟨t.1,h⟩,t.2),fun u t h => p.natural u (⟨t.1,h⟩,t.2)⟩

theorem PartialMap.asMap_onSub (p : PartialMap U X) : p.asMap.onSub = p := rfl

theorem PartialMap.asTrack_onTrack (p : PartialMap (Track.line U) X) :
    p.asTrack.onTrack = p := rfl

theorem Map.onSub_asMap (p : Map U.toSimp X) : p.onSub.asMap = p := rfl

theorem Map.onTrack_asTrack (p : Map (times U.toSimp (simplex 1)) X) :
    p.onTrack.asTrack = p := rfl

end WeakUnits.Pasting
