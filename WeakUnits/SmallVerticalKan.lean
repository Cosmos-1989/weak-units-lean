module
public import WeakUnits.SmallVerticalTests

@[expose] public section

/-! # Endpoint lifting in both presentations of Kan complexes -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section
variable {m n k l : Nat} {L K M : Simp} {X Y : Space.{0} 0}
variable {U V : Sub K}

open Pasting (cylinder_iff)

theorem kan_axis (h : Fibrant X) : KanObject (axis X ()) := by
  apply (cylinder_iff _).mp
  intro K U V i u a b e
  let g : Hom (cylinder (smaller u).obj) X :=
    ⟨fun x => a.val (x.2.val.val,ordinal x.1) x.2.property,
      fun _ s x => a.natural (ordinal s) (x.2.val.val,ordinal x.1) x.2.property⟩
  let f : Hom (describe V).obj X :=
    ⟨fun x => b.val x.val x.property,fun _ s x => b.natural (ordinal s) x.val x.property⟩
  let d : Data (describe V).obj (endMap X) i := ⟨f,endMap _,rfl⟩
  obtain ⟨v,⟨l,_⟩,r⟩ := d.solve (S := smaller u) g
    ⟨Hom.ext fun x => atInput e x.val.val x.property,rfl⟩ (h.lift _ _)
  exact ⟨⟨fun x t => v.app (p := ()) (Coordinates.simplex x.2,⟨x.1,t⟩),
    fun s x t => v.nat () (Coordinates.simplex s) (Coordinates.simplex x.2,⟨x.1,t⟩)⟩,
    PartialMap.ext fun x t => app_eq (n := 0) r (p := ())
      (Coordinates.simplex x.2,⟨⟨x.1,u x.1 t⟩,t⟩),
    PartialMap.ext fun x t => app_eq (n := 0) l (p := ()) ⟨x,t⟩⟩

theorem kan_space (h : KanObject K) : Fibrant (asSpace K) := by
  rintro _ ⟨B,T,i,rfl⟩ a b _
  let u : Below (toSub T) (Pasting.full (axis B ())) := fun _ _ => trivial
  let f : PartialMap (Pasting.Track.line (toSub T)) K :=
    ⟨fun x v => a.app (p := ()) ⟨(Coordinates.simplex x.2,x.1),.inl v⟩,
      fun s x v => a.nat () (Coordinates.simplex s) ⟨(Coordinates.simplex x.2,x.1),.inl v⟩⟩
  let g : PartialMap (Pasting.full (axis B ())) K :=
    ⟨fun x _ => a.app (p := ()) ⟨(atTime i _,x),.inr rfl⟩,
      fun s x _ => a.nat () (Coordinates.simplex s) ⟨(atTime i _,x),.inr rfl⟩⟩
  obtain ⟨t,l,r⟩ := (cylinder_iff _).mpr h i u f g rfl
  refine ⟨⟨fun x => t.val (x.2,ordinal x.1) trivial,
    fun _ s x => t.natural (ordinal s) (x.2,ordinal x.1) trivial⟩,Hom.ext ?_,Hom.ext fun _ => rfl⟩
  rintro p k ⟨⟨d,x⟩,e⟩
  change T.has (p := p) x ∨ d = atTime i k at e
  rcases e with e|rfl
  · exact atInput l (x,ordinal d) e
  exact atInput (k := k) r x trivial

end
end WeakUnits.Rezk.Kan.Basis
