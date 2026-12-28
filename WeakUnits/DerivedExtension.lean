module
public import WeakUnits.ReflectedComposition

@[expose] public section

/-! # Mapping into a local replacement with a strict section on unreplaced arrows -/

namespace WeakUnits.Rezk.Kan.Enriched.Reflection
open Tamsamani Transfer
open Theta (Cat Pre Transform)
open Theta.Positive (Theory Mor)
open Theta.Positive.Parameters (const atVertex)
open Basis (asHom hom_equiv trivial_hom)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {A B D L : Pre C} (P : Theory M)

abbrev derived (A B : Pre C) := maps A (P.obj B)

theorem post_mono (A B : Pre C) : Mono (post P A B) := by
  intro p k x y e
  apply Transform.ext
  intro t n w
  exact P.mono B t n (congrArg (fun a : Transform (A.tensor (Pasting.simplex k)) (P.obj B) =>
    (a.val t).app w) e)

/-- Restriction along the unit has a section extending the chosen
simplicial action of the reflector on the entire original mapping space. -/
theorem extend (A B : Pre C) :
    ∃ q : Hom (derived P A B) (maps (P.obj A) (P.obj B)),
      (post P A B).comp q = map P A B ∧ q.comp (pre P A B) = Hom.id _ :=
  (pre_trivial P A B).mono (post_mono P A B) (map P A B) (Hom.id _) (natural P A B)

def extendMap (A B : Pre C) : Hom (derived P A B) (maps (P.obj A) (P.obj B)) :=
  (extend P A B).choose

theorem on_original (A B : Pre C) : (post P A B).comp (extendMap P A B) = map P A B :=
  (extend P A B).choose_spec.1

theorem restrict_extend (A B : Pre C) : (extendMap P A B).comp (pre P A B) = Hom.id _ :=
  (extend P A B).choose_spec.2

theorem extend_equiv (A B : Pre C) : Invertible (extendMap P A B) :=
  (pre_equiv P A B).cancel_right ((restrict_extend P A B).symm ▸ Invertible.id _)

def mark (A B : Pre C) := (constants A B).comp (post P A B)

theorem mark_mono (A B : Pre C) : Mono (mark P A B) :=
  fun p k _ _ e => constant_mono A B p k (post_mono P A B p k e)

theorem on_mark (A B : Pre C) : (mark P A B).comp (extendMap P A B) = ordinary P A B :=
  (congrArg (Hom.comp (constants A B)) (on_original P A B)).trans (lift P A B).choose_spec.1

theorem extend_unique {q : Hom (derived P A B) (maps (P.obj A) (P.obj B))}
    (u : (post P A B).comp q = map P A B) (v : q.comp (pre P A B) = Hom.id _) :
    SameLift (post P A B) (pre P A B) (extendMap P A B) q :=
  (pre_trivial P A B).stationary (post_mono P A B)
    ((on_original P A B).trans u.symm) ((restrict_extend P A B).trans v.symm)

end
end WeakUnits.Rezk.Kan.Enriched.Reflection
