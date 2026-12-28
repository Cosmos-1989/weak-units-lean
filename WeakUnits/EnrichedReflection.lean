module
public import WeakUnits.LocalizedPointTransport
public import WeakUnits.SmallVerticalKan
public import WeakUnits.PresentedReflection
public import WeakUnits.DiagramHomotopy

@[expose] public section

/-! # Extending the reflector to mapping complexes relative to all ordinary maps -/

namespace WeakUnits.Rezk.Kan.Enriched.Reflection
open Tamsamani Transfer
open Theta (Cat Pre Transform)
open Theta.Positive (Theory Mor)
open Theta.Positive.Parameters (const atVertex)
open Basis (asHom hom_equiv trivial_hom)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {A B D L : Pre C} (P : Theory M)

abbrev maps (A B : Pre C) := asSpace (A.maps B)
abbrev discrete (A B : Pre C) := Tamsamani.Zero.pointwise (Transform A B)

def constants (A B : Pre C) : Hom (discrete A B) (maps A B) :=
  ⟨fun {_ k} f => const (Pasting.simplex k) f,fun _ _ _ => rfl⟩

theorem constant_mono (A B : Pre C) : Mono (constants A B) := by
  intro p k x y e
  exact congrArg (fun t : (A.maps B).obj k =>
    atVertex (K := Pasting.simplex k) (X := A) (Y := B) (Pasting.Arrow.pick 0) t) e

def ordinary (A B : Pre C) : Hom (discrete A B) (maps (P.obj A) (P.obj B)) :=
  ⟨fun {_ k} f => const (Pasting.simplex k) (P.map f),fun _ _ _ => rfl⟩

abbrev pre (A B : Pre C) := asHom ((P.unit A).into (P.obj B))
abbrev post (A B : Pre C) := asHom ((P.unit B).out A)

theorem square (A B : Pre C) : (ordinary P A B).comp (pre P A B) =
    (constants A B).comp (post P A B) :=
  Hom.ext fun {_ k} f => congrArg (const (Pasting.simplex k)) (P.natural f)

theorem lift (A B : Pre C) :
    ∃ e : Hom (maps A B) (maps (P.obj A) (P.obj B)),
      (constants A B).comp e = ordinary P A B ∧ e.comp (pre P A B) = post P A B :=
  (trivial_hom (P.universal A (P.model B))).mono (constant_mono A B)
    (ordinary P A B) (post P A B) (square P A B)

def map (A B : Pre C) : Hom (maps A B) (maps (P.obj A) (P.obj B)) := (lift P A B).choose

theorem point {k : Nat} (f : Transform A B) :
    (map P A B).app (p := ()) (k := k) (const (Pasting.simplex k) f) =
      const (Pasting.simplex k) (P.map f) :=
  app_eq (n := 0) (p := ()) (k := k) (lift P A B).choose_spec.1 f

theorem natural (A B : Pre C) : (map P A B).comp (pre P A B) = post P A B :=
  (lift P A B).choose_spec.2

end
end WeakUnits.Rezk.Kan.Enriched.Reflection
