module
public import WeakUnits.DerivedComposition

@[expose] public section

/-! # Comparing products of extensions relative to ordinary pairs and either unit -/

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

def extendAfter (A B D : Pre C) := (composeMap P A B D).comp (extendMap P A D)

def extendFirst (A B D : Pre C) :=
  (prodMap (extendMap P A B) (extendMap P B D)).comp (multiply (P.obj A) (P.obj B) (P.obj D))

theorem product_square (A B D : Pre C) :
    (extendAfter P A B D).comp (pre P A D) = (extendFirst P A B D).comp (pre P A D) := by
  apply Hom.ext
  intro p k x
  refine (app_eq (n := 0) (k := k) (p := ()) (restrict_extend P A D) (mul P x.1 x.2)).trans ?_
  exact congrArg (fun z => compose (K := Pasting.simplex k) (X := A) (Y := P.obj B)
    (Z := P.obj D) z (rep P x.2))
      (app_eq (n := 0) (k := k) (p := ()) (restrict_extend P A B) x.1).symm

abbrev pairs (A B D : Pre C) := prod (derived P A B) (derived P B D)

def diagonal {A B : Pre C} (e : A = B) : Transform A B := e ▸ Transform.id A

def stationary (A B D : Pre C) : Part (pairs P A B D) where
  has {_ k} t := (∃ e : A = B, t.1 = ofArrow P k (diagonal e)) ∨
    (∃ e : B = D, t.2 = ofArrow P k (diagonal e)) ∨
    ∃ (f : Transform A B) (g : Transform B D), t = (ofArrow P k f,ofArrow P k g)
  stable := by
    rintro p q k l b s ⟨x,y⟩ (⟨e,h⟩|⟨e,h⟩|⟨f,g,h⟩)
    · exact .inl ⟨e,congrArg ((derived P A B).res b s) h⟩
    · exact .inr (.inl ⟨e,congrArg ((derived P B D).res b s) h⟩)
    · exact .inr (.inr ⟨f,g,congrArg ((pairs P A B D).res b s) h⟩)

theorem ordinary_reps (f : Transform A B) (g : Transform B D) :
    rep P (mul P (ofArrow P k f) (ofArrow P k g)) =
      compose (K := Pasting.simplex k) (X := P.obj A) (Y := P.obj B) (Z := P.obj D)
        (rep P (ofArrow P k f)) (rep P (ofArrow P k g)) := by
  rw [ordinary_mul,rep_arrow,rep_arrow,rep_arrow,P.map_seq]
  rfl

end
end WeakUnits.Rezk.Kan.Enriched.Reflection
