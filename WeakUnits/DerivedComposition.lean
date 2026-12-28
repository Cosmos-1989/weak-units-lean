module
public import WeakUnits.DerivedExtension

@[expose] public section

/-! # Strict units and multiplication of simplices of derived mapping complexes -/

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

abbrev sim (A B : Pre C) (k : Nat) := (derived P A B).pt () k
abbrev rep (f : sim P A B k) := (extendMap P A B).app (p := ()) (k := k) f

def composeMap (A B D : Pre C) :
    Hom (prod (derived P A B) (derived P B D)) (derived P A D) :=
  (prodMap (Hom.id _) (extendMap P B D)).comp (multiply A (P.obj B) (P.obj D))

abbrev mul (f : sim P A B k) (g : sim P B D k) : sim P A D k :=
  (composeMap P A B D).app (p := ()) (k := k) (f,g)

abbrev ofArrow (k : Nat) (f : Transform A B) : sim P A B k :=
  (mark P A B).app (p := ()) (k := k) f

theorem rep_arrow (f : Transform A B) :
    rep P (ofArrow P k f) = const (Pasting.simplex k) (P.map f) :=
  app_eq (n := 0) (k := k) (p := ()) (on_mark P A B) f

theorem rep_unit (A : Pre C) :
    rep P (ofArrow P k (Transform.id A)) = const (Pasting.simplex k) (Transform.id (P.obj A)) :=
  (rep_arrow P _).trans (congrArg (const (Pasting.simplex k)) (P.map_id A))

theorem left (f : sim P A B k) : mul P (ofArrow P k (Transform.id A)) f = f :=
  app_eq (n := 0) (k := k) (p := ()) (restrict_extend P A B) f

theorem right (f : sim P A B k) : mul P f (ofArrow P k (Transform.id B)) = f :=
  congrArg (compose (K := Pasting.simplex k) (X := A) (Y := P.obj B) (Z := P.obj B) f)
    (rep_unit P B)

theorem ordinary_mul (f : Transform A B) (g : Transform B D) :
    mul P (ofArrow P k f) (ofArrow P k g) = ofArrow P k (f.thenMap g) := by
  refine (congrArg (compose (K := Pasting.simplex k) (X := A) (Y := P.obj B) (Z := P.obj D)
    (ofArrow P k f)) (rep_arrow P g)).trans ?_
  exact congrArg (fun a => const (Pasting.simplex k) (f.thenMap a)) (P.natural g)

end
end WeakUnits.Rezk.Kan.Enriched.Reflection
