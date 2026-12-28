module
public import WeakUnits.SmallVerticalEquivalence

@[expose] public section

/-! # Translation of relative lifting tests for simplicial maps -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section
variable {m n k l : Nat} {L K M : Simp} {X Y : Space.{0} 0}
variable {U V : Sub K}

def describe (U : Sub K) : Part (asSpace K) where
  has := U.has
  stable _ s _ h := U.stable (ordinal s) h

def smaller (_u : Below U V) : Part (describe V).obj where
  has x := U.has x.val
  stable _ s _ h := U.stable (ordinal s) h

def toSub (T : Part X) : Sub (axis X ()) where
  has := fun x => T.has (p := ()) x
  stable s _ h := T.stable () (Coordinates.simplex s) h

theorem atInput {a b : PartialMap U L} (e : a = b) (x : K.obj k) (u : U.has x) :
    a.val x u = b.val x u := congrArg (fun t : PartialMap U L => t.val x u) e

theorem trivial_map {f : Hom X Y} (h : Trivial f) :
    TrivialFibration (asMap f) := by
  intro K U V u a b e
  let α : Hom (smaller u).obj X :=
    ⟨fun x => a.val x.val.val x.property,fun _ s x => a.natural (ordinal s) x.val.val x.property⟩
  let β : Hom (describe V).obj Y :=
    ⟨fun x => b.val x.val x.property,fun _ s x => b.natural (ordinal s) x.val x.property⟩
  obtain ⟨d,l,r⟩ := h ⟨_,smaller u⟩ trivial α β
    (Hom.ext fun x => congrArg (fun t => PartialMap.val t x.val.val x.property) e)
  exact ⟨⟨fun x v => d.app (p := ()) ⟨x,v⟩,
    fun s x v => d.nat () (Coordinates.simplex s) ⟨x,v⟩⟩,
    PartialMap.ext fun x v => app_eq (n := 0) l (p := ()) ⟨⟨x,u x v⟩,v⟩,
    PartialMap.ext fun x v => app_eq (n := 0) r (p := ()) ⟨x,v⟩⟩

theorem trivial_hom {f : Map L M} (d : TrivialFibration f) :
    Trivial (asHom f) := by
  rintro ⟨T,A⟩ _ a b e
  let u : Below (toSub A) (Pasting.full (axis T ())) := fun _ _ => trivial
  let α : PartialMap (toSub A) L :=
    ⟨fun x v => a.app (p := ()) ⟨x,v⟩,fun s x v => a.nat () (Coordinates.simplex s) ⟨x,v⟩⟩
  let β : PartialMap (Pasting.full (axis T ())) M :=
    ⟨fun x _ => b.app (p := ()) x,fun s x _ => b.nat () (Coordinates.simplex s) x⟩
  obtain ⟨t,l,r⟩ := d u α β (PartialMap.ext fun x v => app_eq (n := 0) e (p := ()) ⟨x,v⟩)
  exact ⟨⟨fun x => t.val x trivial,fun _ s x => t.natural (ordinal s) x trivial⟩,
    Hom.ext fun {_ k} x => atInput (k := k) l x.val x.property,
    Hom.ext fun {_ k} x => atInput (k := k) r x trivial⟩

end
end WeakUnits.Rezk.Kan.Basis
