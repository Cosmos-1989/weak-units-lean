module
public import WeakUnits.MarkedStringPresentation

@[expose] public section

/-! # Complete presentations for marked strings and for any equivalent relative target -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

variable (R : Choice n)

abbrev base := (forgetAll R).comp (MG.localize (identities n))

abbrev shown := (display R).comp (CSS.unit _)

theorem original : Presents (dk R) (base R) where
  complete := CSS.isComplete _
  lands Z := MG.into (base R) (dk R) Z (fun x h =>
    MG.localizes_arrows (identities n) ((forgetAll R).app x) h)
  test h := (MG.localization (identities n) h).invertible.comp (marked_mapping R h.fibrant)

theorem represented (c : Invertible (CSS.induced (realization n))) :
    Presents (dk R) (shown R) where
  complete := CSS.complete _
  lands Z := fun x => lands R Z ((Rezk.Kan.restrict (CSS.unit _) Z).app x)
  test h := (CSS.universal _ h).invertible.comp (universal R c h)

variable {C : Relative.{1,0}} {Y : Tamsamani.Space.{1} 1}
    (F : RelFun (source n) C) {i : Tamsamani.Hom (MG.ordinary C) Y}

abbrev along (i : Tamsamani.Hom (MG.ordinary C) Y) :=
  ((forgetAll R).comp (MG.onOrdinary F)).comp i

theorem along_presents (c : MG.Equivalence F) (v : MG.Presents i) :
    Presents (dk R) (along R F i) where
  complete := v.complete
  lands Z := MG.into (along R F i) (dk R) Z (fun x h =>
    v.arrows _ (MG.carries F ((forgetAll R).app x) h))
  test h := ((v.universal h).comp (c h)).comp (marked_mapping R h.fibrant)

theorem transferred (c : MG.Equivalence F) (v : MG.Presents i)
    (u : Invertible (CSS.induced (realization n))) :
    ∃ f : Tamsamani.Hom (CSS.completion (Enriched.marked (truncated n).contains)) Y,
      Homotopic ((shown R).comp f) (along R F i) ∧ Invertible f ∧
        ∀ g : Tamsamani.Hom _ Y, Homotopic ((shown R).comp g) (along R F i) → Homotopic g f :=
  (represented R u).compare (along_presents R F c v)

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
