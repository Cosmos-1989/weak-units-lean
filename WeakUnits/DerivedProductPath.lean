module
public import WeakUnits.DerivedRepresentatives

@[expose] public section

/-! # A normalized product homotopy for representatives -/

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

theorem stationary_product (A B D : Pre C) :
    (incl (stationary P A B D)).comp (extendAfter P A B D) =
      (incl (stationary P A B D)).comp (extendFirst P A B D) := by
  apply Hom.ext
  rintro ⟨⟩ k ⟨⟨x,y⟩,h⟩
  change rep P (mul P x y) =
    compose (K := Pasting.simplex k) (X := P.obj A) (Y := P.obj B) (Z := P.obj D) (rep P x) (rep P y)
  rcases h with ⟨e,s⟩|⟨e,s⟩|⟨f,g,e⟩
  · subst B
    change x = ofArrow P k (Transform.id A) at s
    subst x
    erw [left,rep_unit]
    rfl
  · subst D
    change y = ofArrow P k (Transform.id B) at s
    subst y
    erw [right,rep_unit]
    rfl
  · have s := congrArg Prod.fst e
    have t := congrArg Prod.snd e
    change x = ofArrow P k f at s
    change y = ofArrow P k g at t
    erw [s,t]
    exact ordinary_reps P f g

theorem product_path (A B D : Pre C) :
    SameLift (incl (stationary P A B D)) (pre P A D)
      (extendAfter P A B D) (extendFirst P A B D) :=
  (pre_trivial P A D).stationary (fun _ _ _ _ e => Subtype.ext e)
    (stationary_product P A B D) (product_square P A B D)

def productPath (A B D : Pre C) :=
  (product_path P A B D).path.choose

theorem fixed (x : sim P A B k) (y : sim P B D k)
    (e : (stationary P A B D).has (p := ()) (k := k) (x,y)) (t : Delta k 1) :
    (productPath P A B D).app (p := ()) (k := k) (t,x,y) = rep P (mul P x y) :=
  app_eq (n := 0) (k := k) (p := ()) (product_path P A B D).path.choose_spec.2.2.2 (t,⟨(x,y),e⟩)

theorem over_input (x : sim P A B k) (y : sim P B D k) (t : Delta k 1) :
    (pre P A D).app ((productPath P A B D).app (p := ()) (k := k) (t,x,y)) = mul P x y :=
  (app_eq (n := 0) (k := k) (p := ()) (product_path P A B D).path.choose_spec.2.2.1 (t,x,y)).trans
    (app_eq (n := 0) (k := k) (p := ()) (restrict_extend P A D) (mul P x y))

end
end WeakUnits.Rezk.Kan.Enriched.Reflection
