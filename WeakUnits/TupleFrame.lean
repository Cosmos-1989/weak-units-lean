module
public import WeakUnits.LevelwiseInverses
public import WeakUnits.TamsamaniFibres
public import WeakUnits.LargeFibrantPowers

@[expose] public section

/-! # Test objects and strict tuple fibres in the universe of relative nerves -/

namespace WeakUnits.Rezk.Kan.TupleFrame
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

variable {A : Space.{0} n} {X Y : Space.{1} n} {f : Hom X Y}

def enlarge (A : Space.{0} n) : Space.{1} n where
  pt p k := ULift.{1} (A.pt p k)
  res b s x := ⟨A.res b s x.down⟩
  ident x := congrArg ULift.up (A.ident x.down)
  comp b c s t x := congrArg ULift.up (A.comp b c s t x.down)

def enter (A : Space.{0} n) : Hom A (enlarge A) := ⟨ULift.up,fun _ _ _ => rfl⟩
def leave (A : Space.{0} n) : Hom (enlarge A) A := ⟨ULift.down,fun _ _ _ => rfl⟩

def largePart (U : Part A) : Part (enlarge A) where
  has x := U.has x.down
  stable b s _ h := U.stable b s h

theorem shrink (U : Part A) (d : Lift (largePart U) f) : Lift U f := by
  intro g h e
  let t : Hom (largePart U).obj U.obj := ⟨fun x => ⟨x.val.down,x.property⟩,fun _ _ _ => rfl⟩
  obtain ⟨w,u,v⟩ := d (t.comp g) ((leave A).comp h) (congrArg (Hom.comp t) e)
  exact ⟨(enter A).comp w,Hom.ext fun x => app_eq u ⟨⟨x.val⟩,x.property⟩,
    Hom.ext fun x => app_eq v ⟨x⟩⟩

theorem shrinkTube (U : Part A) (i : Fin 2) (d : Lift (tube (largePart U) i) f) :
    Lift (tube U i) f := by
  intro g h e
  let t : Hom (tube (largePart U) i).obj (tube U i).obj :=
    ⟨fun x => ⟨(x.val.1,x.val.2.down),x.property⟩,fun _ _ _ => rfl⟩
  obtain ⟨w,u,v⟩ := d (t.comp g) ((cyl (leave A)).comp h) (congrArg (Hom.comp t) e)
  exact ⟨(cyl (enter A)).comp w,
    Hom.ext fun x => app_eq u ⟨(x.val.1,⟨x.val.2⟩),x.property⟩,
    Hom.ext fun x => app_eq v (x.1,⟨x.2⟩)⟩

theorem trivial_iff : Trivial f ↔ Lifts f := by
  refine ⟨Trivial.lifts,?_⟩
  intro h t _
  apply shrink
  intro g a e
  obtain ⟨w,s,u⟩ := h _ _ g a (fun x => app_eq e x)
  exact ⟨w,Hom.ext s,Hom.ext u⟩

theorem trivial_tuple {X Y : Space.{1} (n+1)} {f : Hom X Y} (d : Trivial f)
    (a : Tuple X m) : Trivial (fibreNat f a) :=
  trivial_iff.mpr (tuple_lifts d.lifts a)

end
end WeakUnits.Rezk.Kan.TupleFrame
