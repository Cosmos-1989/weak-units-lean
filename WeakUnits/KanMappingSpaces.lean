module
public import WeakUnits.EntireDiagrams
public import WeakUnits.InvariantFamilies

@[expose] public section

/-! # Kan complexes of natural transformations and marked transformations -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

def voidDiagram (W : Wide C) : Space W where
  obj _ := Pasting.discrete Empty
  act _ _ := Pasting.identity _
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def uniqueMap (P : Space W) : Mor (voidDiagram W) P :=
  ⟨fun _ => ⟨fun t => Empty.elim t,fun _ t => Empty.elim t⟩,fun _ _ t => Empty.elim t⟩

theorem Fibrant.mapping_kan (k : Fibrant R) (P : Space W) : KanObject (P.maps R) := by
  intro K U V i w a
  let b : Pasting.PartialMap V ((voidDiagram W).maps R) :=
    ⟨fun _ _ => ⟨fun _ => ⟨fun t => Empty.elim t.1,fun _ t => Empty.elim t.1⟩,
      fun _ _ t => Empty.elim t.1⟩,fun _ _ _ => Mor.ext fun _ _ t => Empty.elim t.1⟩
  obtain ⟨s,e,_⟩ := k.maps_kan (a := uniqueMap P) (fun _ _ t => Empty.elim t)
    i w a b (Pasting.PartialMap.ext fun _ _ => Mor.ext fun _ _ t => Empty.elim t.1)
  exact ⟨s,e⟩

theorem Entire.mapping_kan (X : Pre C) (k : InjectiveFibrant T) : KanObject (X.maps T) := by
  intro K U V u w a
  let e := unrestricted X T
  obtain ⟨t,h⟩ := Fibrant.mapping_kan (injective k) (whole X) u w (a.post e.to)
  exact ⟨t.post e.inv,congrArg (fun b => b.post e.inv) h⟩

theorem Marking.kan {B : Collapses C} (A : Marking B P) (k : Fibrant (restrict W T)) :
    KanObject (A.valid T).toSimp :=
  Pasting.ComponentsOf.kan (fun e => A.components e) (k.mapping_kan P)

end Positive
end WeakUnits.Theta
