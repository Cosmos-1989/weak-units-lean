module
public import WeakUnits.PushoutPasting
public import WeakUnits.PrincipalWallExtension
public import WeakUnits.PushoutMapping

@[expose] public section

/-! # The principal pushout of Lemma 9.2 and its augmentation relative to the old part -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
open Replacements (principal includePrevious intoPartial)
variable (S : Stage B)
open Replacements (constantPart simplify)

theorem change_wall :
    SmallObject.Pushout S.tubeMap S.forget
      (Replacements.collapse B S.domain) S.land.const :=
  (SmallObject.Pushout.right_of_composite S.tube_pushout
    (p := S.forget) (q := Replacements.collapse B S.domain)
    S.globe_pushout S.tube_commutes.symm).flip

abbrev intermediate := partialResolution B S.domain
abbrev inclusion := Replacements.previous B S.domain
abbrev upper := S.tubeMap.thenMap (intoPartial B S.domain)
abbrev globeIn := S.land.const.thenMap (constantPart S.domain)

theorem principal_square :
    SmallObject.Pushout S.upper S.forget (simplify S.old) S.globeIn :=
  S.change_wall.composite (Replacements.principal_pushout S.old)

theorem under_previous :
    S.inclusion.thenMap (simplify S.old) = Attachment.previous S.old :=
  Replacements.previous_collapse S.old

theorem under_wall :
    S.ends.thenMap S.upper = S.wall.const.thenMap S.inclusion :=
  congrArg (fun u => u.thenMap (intoPartial B S.domain)) S.tube_pushout.comm

theorem project_globe :
    S.globeIn.thenMap (project S.domain) = (yoneda P S.globe.label).const := rfl

theorem project_previous :
    (S.inclusion.thenMap (simplify S.old)).thenMap (project S.domain) = B.embed.const := rfl

/-- The bottom right corner of the strict pushout resolves the intended
presheaf by an objectwise homotopy equivalence under B. -/
theorem resolved_square :
    SmallObject.Pushout S.upper S.forget (simplify S.old) S.globeIn ∧
      (∀ x, HEquiv ((project S.domain).val x)) ∧
      (∀ (T : Pre C), InjectiveFibrant T → HEquiv ((project S.domain).into T)) ∧
      S.ends.thenMap S.upper = S.wall.const.thenMap S.inclusion ∧
      S.globeIn.thenMap (project S.domain) = (yoneda P S.globe.label).const ∧
      (S.inclusion.thenMap (simplify S.old)).thenMap (project S.domain) = B.embed.const :=
  ⟨S.principal_square,project_equiv _,fun _ => into_equiv _,S.under_wall,
    S.project_globe,S.project_previous⟩

end Stage

end WeakUnits.Theta.Attachment
