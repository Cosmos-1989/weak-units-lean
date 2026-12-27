module
public import WeakUnits.TupleTube

@[expose] public section

/-! # Kan complexes of arrows and fibrant spaces of strings with prescribed vertices -/

namespace WeakUnits.Rezk.Kan.TupleFrame
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{1} n} {X Y : Space.{1} (n+1)} {f : Hom X Y} {a : Tuple X m}

theorem terminal_fibre (a : Tuple (terminal (n+1)) m) :
    Fibrant (fibre (terminal (n+1)) a) := by
  intro t _ u b _
  let s : Hom t.space (fibre (terminal (n+1)) a) :=
    ⟨fun _ => ⟨PUnit.unit,fun _ => rfl⟩,fun _ _ _ => rfl⟩
  exact ⟨s,Hom.ext (fun _ => Subtype.ext rfl),Hom.ext fun _ => rfl⟩

theorem fibrant_tuple (h : Fibrant X) (a : Tuple X m) : Fibrant (fibre X a) :=
  (fibre_tuple (f := endMap X) h a).domain (terminal_fibre _)

theorem comp {Z : Space.{1} (n+1)} (g : Hom Y Z) (h : Hom X Y) (a : Tuple X m) :
    (fibreNat h a).comp (fibreNat g (fun i => h.app (a i))) = fibreNat (h.comp g) a := rfl

theorem equation {Z : Space.{1} (n+1)} (g : Hom Y Z) (h : Hom X Y)
    (j : Hom X Z) (e : h.comp g = j) (a : Tuple X m) :
    Invertible (fibreNat h a) → Invertible (fibreNat g (fun i => h.app (a i))) →
      Invertible (fibreNat j a) := by
  subst j
  exact fun u v => Invertible.comp u v

end
end WeakUnits.Rezk.Kan.TupleFrame
