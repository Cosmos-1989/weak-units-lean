module
public import WeakUnits.EnrichedReflection

@[expose] public section

/-! # Local mapping complexes and the criterion for enriched equivalence -/

namespace WeakUnits.Rezk.Kan.Enriched.Reflection
open Tamsamani Transfer
open Theta (Cat Pre Transform)
open Theta.Positive (Theory Mor)
open Theta.Positive.Parameters (const atVertex)
open Basis (asHom hom_equiv trivial_hom)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {A B D L : Pre C} (P : Theory M)

open Theta.Positive.Entire (asMor whole injective)
open Theta.Positive (unrestricted)
open Theta.Positive.Entire (mapping_kan)
open Pasting (HEquiv)

theorem out_equiv {f : Transform B D} (w : Theory.Pointwise f)
    (h : Theta.InjectiveFibrant B) (k : Theta.InjectiveFibrant D) (A : Pre C) :
    HEquiv (f.out A) :=
  ((HEquiv.of_iso (unrestricted A B)).comp
    (Mor.out_equiv (a := asMor f) w (injective h) (injective k) (whole A))).comp
      (HEquiv.of_iso (unrestricted A D).symm)

include P in
theorem kan (A : Pre C) (k : M B) : Fibrant (maps A B) :=
  Basis.kan_space (mapping_kan A (P.fibrant k))

theorem pre_trivial (A B : Pre C) : Trivial (pre P A B) :=
  trivial_hom (P.universal A (P.model B))

theorem pre_equiv (A B : Pre C) : Invertible (pre P A B) :=
  (pre_trivial P A B).invertible

theorem post_equiv (A : Pre C) (k : M B) : Invertible (post P A B) :=
  hom_equiv (out_equiv (P.on_model k) (P.fibrant k) (P.fibrant (P.model _)) A)

theorem equivalence (A : Pre C) (k : M B) : Invertible (map P A B) :=
  (pre_equiv P A B).cancel_right ((natural P A B).symm ▸ post_equiv P A k)

theorem unique_over {E : Tamsamani.Space.{0} 0}
    {f g : Hom E (maps (P.obj A) (P.obj B))}
    (e : f.comp (pre P A B) = g.comp (pre P A B)) : Homotopic f g := by
  apply (pre_equiv P A B).reflect
  rw [e]
  exact .refl _

end
end WeakUnits.Rezk.Kan.Enriched.Reflection
