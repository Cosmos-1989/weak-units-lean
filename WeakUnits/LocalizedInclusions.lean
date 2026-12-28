module
public import WeakUnits.LocalizedPointTransport

@[expose] public section

/-! # Monomorphisms of the constant simplices of ordinary arrows into the localization -/

namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative RelFun)
open Tamsamani Transfer
noncomputable section
variable {A : Relative.{1,0}} (u : Ids A) (x y : A.Obj)

theorem mono_localize : Mono (localize u) := by
  intro p k a b h
  apply mono_include u p k
  exact Tree.seed.inj (congrArg Subtype.val h)

theorem segment_injective {f g : A.Hom x y}
    (h : segment (A := A) f = segment (A := A) g) : f = g := by
  have e : HEq ((segment (A := A) f).arrow (show (0 : Fin 2) ≤ 1 by decide))
      ((segment (A := A) g).arrow (show (0 : Fin 2) ≤ 1 by decide)) :=
    (show ∀ r s : Chain A 1, r = s →
      HEq (r.arrow (show (0 : Fin 2) ≤ 1 by decide)) (s.arrow (show (0 : Fin 2) ≤ 1 by decide))
      from fun _ _ h => by cases h; rfl) _ _ h
  exact eq_of_heq e

theorem localized_mono : Mono (localizedPoints u x y) := by
  intro p k a b h
  apply segment_injective (A := A) x y
  exact mono_localize u edge k (congrArg Subtype.val h)

end
end WeakUnits.Rezk.Kan.MG
