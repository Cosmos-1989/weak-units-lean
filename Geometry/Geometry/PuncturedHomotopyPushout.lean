module
public import Geometry.MonicCobaseSquare
public import Geometry.PrincipalHomotopyPushout
public import WeakUnits.PuncturedPushout

@[expose] public section

/-! # The punctured bar square is a homotopy pushout over the ordinary attachment -/
namespace WeakUnits.Geometry.Sites.Punctured
open CategoryTheory Limits
open Theta Theta.Site
noncomputable section
variable {C : Theta.Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : CutMaps.Thin}
    (D : Presentation S A I) (H : Collapse C S) (c : Join.Conical I)

theorem ordinary : IsPushout (transform (D.includeBar H)) (transform (D.attachBar H))
    (transform (D.resolve H)) (transform D.base) :=
  pushout_of_read (D.pushout H)

theorem strict_model : Cobase.Derived (transform (D.includeBar H)) (transform (D.attachBar H))
    (transform (D.resolve H)) (transform D.base) :=
  Cobase.derived_of_mono (ordinary D H) ((mono_iff _).mpr (D.include_mono H))

include H c

theorem weak : pointwise C (transform D.project) :=
  (pointwise_iff _).mpr fun t => (Pasting.weakMap_iff _).mpr (D.weak H c t)

theorem homotopy_pushout :
    Cobase.Derived (transform (D.includeBar H)) (transform (D.attachBar H))
      (transform (D.evaluate H)) (transform A.embed.const) :=
  (strict_model D H).augment (weak D H c)

end
end WeakUnits.Geometry.Sites.Punctured
