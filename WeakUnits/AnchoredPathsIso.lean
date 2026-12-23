module
public import WeakUnits.AnchoredFibration
public import WeakUnits.NaturalPaths

@[expose] public section

/-! # The second strict fibre imposes the other prescribed endpoint -/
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

def mark (i : Fin 2) : (side p w i).obj 0 :=
  ⟨e i,(h i).trans (Y.constant_zero _).symm⟩

abbrev double := (fibre (start p w (mark p w e h 1)) (mark p w e h 0)).toSimp

def insert : Map (Extensions p e w) (double p w e h) where
  app z :=
    ⟨⟨⟨z.val,Map.ext fun t => (z.property t.1 t.2).2⟩,
      Subtype.ext ((z.property (const 1 _) (Arrow.ident _)).1 (.inr rfl))⟩,
      Subtype.ext ((z.property (const 0 _) (Arrow.ident _)).1 (.inl rfl))⟩
  natural _ _ := rfl

abbrev underlying (z : (double p w e h).obj n) : (path X).obj n := z.val.val.val

theorem read_side (z : (double p w e h).obj n) (v : Arrow m n) (i : Fin 2) :
    (underlying p w e h z).app (const i _,v) = X.constant (e i) m := by
  let r := (double p w e h).act v z
  have a : i = 0 ∨ i = 1 := by omega
  rcases a with rfl|rfl
  · exact congrArg Subtype.val r.property
  exact congrArg Subtype.val r.val.property

def extract : Map (double p w e h) (Extensions p e w) where
  app z := ⟨underlying p w e h z,by
    intro m u v
    constructor
    · rintro (rfl|rfl)
      · exact read_side p w e h z v 0
      exact read_side p w e h z v 1
    exact congrArg (fun q : (path Y).obj _ => q.app (u,v)) z.val.val.property⟩
  natural _ _ := rfl

def iso : SimpIso (Extensions p e w) (double p w e h) :=
  ⟨insert p w e h,extract p w e h,fun _ => rfl,fun _ => rfl⟩

end Moving
end WeakUnits.Pasting.Fillers
