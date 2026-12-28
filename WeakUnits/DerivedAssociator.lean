module
public import WeakUnits.DerivedProductPath

@[expose] public section

/-! # A single simplicial associator constant whenever an input is a unit -/

namespace WeakUnits.Rezk.Kan.Enriched.Reflection
open Tamsamani Transfer
open Theta (Cat Pre Transform)
open Theta.Positive (Theory Mor)
open Theta.Positive.Parameters (const atVertex)
open Basis (asHom hom_equiv trivial_hom)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {A B D L : Pre C} (P : Theory M)

open Theta.Positive.Parameters (compose)
variable {k : Nat}

abbrev triples (A B D L : Pre C) := prod (derived P A B) (pairs P B D L)

def associateRight (A B D L : Pre C) : Hom (triples P A B D L) (derived P A L) :=
  (prodMap (Hom.id _) (composeMap P B D L)).comp (composeMap P A B L)

def associateLeft (A B D L : Pre C) : Hom (triples P A B D L) (derived P A L) :=
  ⟨fun x => mul P (mul P x.1 x.2.1) x.2.2,fun b s x =>
    (congrArg (fun z => mul P z ((derived P D L).res b s x.2.2))
      ((composeMap P A B D).nat b s (x.1,x.2.1))).trans
    ((composeMap P A D L).nat b s (mul P x.1 x.2.1,x.2.2))⟩

def reshuffle (A B D L : Pre C) :
    Hom (cylinder (triples P A B D L)) (prod (derived P A B) (cylinder (pairs P B D L))) :=
  ⟨fun x => (x.2.1,x.1,x.2.2),fun _ _ _ => rfl⟩

def associator (A B D L : Pre C) :
    Hom (cylinder (triples P A B D L)) (derived P A L) :=
  ((reshuffle P A B D L).comp (prodMap (Hom.id _) (productPath P B D L))).comp
    (multiply A (P.obj B) (P.obj L))

theorem ends (A B D L : Pre C) :
    evaluate (associator P A B D L) 0 = associateRight P A B D L ∧
    evaluate (associator P A B D L) 1 = associateLeft P A B D L := by
  obtain ⟨l,r,_⟩ := (product_path P B D L).path.choose_spec
  constructor
  · exact Hom.ext fun {_ k} x =>
      congrArg (compose (K := Pasting.simplex k) (X := A) (Y := P.obj B) (Z := P.obj L) x.1)
        (app_eq l x.2)
  exact Hom.ext fun {_ k} x =>
    congrArg (compose (K := Pasting.simplex k) (X := A) (Y := P.obj B) (Z := P.obj L) x.1)
      (app_eq r x.2)

theorem stationary_last (x : sim P A B k) (y : sim P B D k) (z : sim P D L k)
    (e : (stationary P B D L).has (p := ()) (k := k) (y,z)) (t : Delta k 1) :
    (associator P A B D L).app (p := ()) (k := k) (t,x,y,z) = mul P x (mul P y z) :=
  congrArg (compose (K := Pasting.simplex k) (X := A) (Y := P.obj B) (Z := P.obj L) x)
    (fixed P y z e t)

theorem stationary_first (y : sim P A D k) (z : sim P D L k) (t : Delta k 1) :
    (associator P A A D L).app (p := ()) (k := k)
      (t,ofArrow P k (Transform.id A),y,z) = mul P y z :=
  over_input P y z t

end
end WeakUnits.Rezk.Kan.Enriched.Reflection
