module
public import WeakUnits.ReflectedMappingTests
public import WeakUnits.StationaryLiftingFamilies

@[expose] public section

/-! # Simplicial composition after reflection, stationary on all ordinary pairs -/

namespace WeakUnits.Rezk.Kan.Enriched.Reflection
open Tamsamani Transfer
open Theta (Cat Pre Transform)
open Theta.Positive (Theory Mor)
open Theta.Positive.Parameters (const atVertex)
open Basis (asHom hom_equiv trivial_hom)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {A B D L : Pre C} (P : Theory M)

open Theta.Positive.Parameters (compose)

def multiply (A B D : Pre C) : Hom (prod (maps A B) (maps B D)) (maps A D) :=
  ⟨fun x => compose x.1 x.2,fun _ _ _ => rfl⟩

def pins (A B D : Pre C) := prodMap (constants A B) (constants B D)

theorem pins_mono (A B D : Pre C) : Mono (pins A B D) :=
  fun p k _ _ h => Prod.ext (constant_mono A B p k (congrArg Prod.fst h))
    (constant_mono B D p k (congrArg Prod.snd h))

def first (A B D : Pre C) := (multiply A B D).comp (map P A D)

def second (A B D : Pre C) :=
  (prodMap (map P A B) (map P B D)).comp (multiply (P.obj A) (P.obj B) (P.obj D))

theorem on_pins (A B D : Pre C) :
    (pins A B D).comp (first P A B D) = (pins A B D).comp (second P A B D) := by
  apply Hom.ext
  intro p k x
  exact (point P (k := k) (x.1.thenMap x.2)).trans
    ((congrArg (const (Pasting.simplex k)) (P.map_seq x.1 x.2)).trans
      (congr (congrArg (compose (K := Pasting.simplex k) (X := P.obj A) (Y := P.obj B) (Z := P.obj D))
        (point P (k := k) x.1).symm) (point P (k := k) x.2).symm))

theorem on_base (A B D : Pre C) :
    (first P A B D).comp (pre P A D) = (second P A B D).comp (pre P A D) := by
  apply Hom.ext
  intro p k x
  have u := app_eq (n := 0) (p := ()) (k := k) (natural P A B) x.1
  have v := app_eq (n := 0) (p := ()) (k := k) (natural P B D) x.2
  refine (app_eq (n := 0) (p := ()) (k := k) (natural P A D) (compose x.1 x.2)).trans ?_
  refine (congrArg (compose (K := Pasting.simplex k) (X := A) (Y := B) (Z := P.obj D) x.1) v.symm).trans ?_
  exact congrArg (fun t => compose (K := Pasting.simplex k) (X := A) (Y := P.obj B)
    (Z := P.obj D) t ((map P B D).app x.2)) u.symm

theorem composition (A B D : Pre C) :
    SameLift (pins A B D) (pre P A D) (first P A B D) (second P A B D) :=
  (pre_trivial P A D).stationary (pins_mono A B D) (on_pins P A B D) (on_base P A B D)

end
end WeakUnits.Rezk.Kan.Enriched.Reflection
