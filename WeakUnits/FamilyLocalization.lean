module
public import WeakUnits.StraighteningFunctors

@[expose] public section

/-! # Equivalence of the localizations of fibrations and cartesian simplicial families -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Ordinary (Change RelFun Zigzag DiagramInverses LocalizedInverses)
variable (S)

def counitChange : Change ((straighten S).follow (unstraighten S)) (.identity (bundles S)) where
  val M := ⟨eval M.map,eval_over M.map⟩
  weak M := eval_fibre M.map M.kan
  natural _ := rfl

def unitChange : Change (.identity (diagrams S)) ((unstraighten S).follow (straighten S)) where
  val M := ⟨unit M.map,unit_over M.map⟩
  weak M := unit_equiv M.fibrant M.cartesian
  natural {M N} f := Subtype.ext
    (unit_natural (q := M.map) (t := N.map) f.val (identity S) f.property)

theorem family_diagrams : DiagramInverses (straighten S) (unstraighten S) :=
  ⟨fun _ v => ((Zigzag.step (counitChange S)).rev.pre v),.step (unitChange S)⟩

theorem family_localization : LocalizedInverses (straighten S) (unstraighten S) :=
  (family_diagrams S).localize_both (bundle_laws S) (diagram_laws S)
    (bundle_ids S) (diagram_ids S)

theorem family_equivalence : Rezk.Kan.MG.Equivalence (straighten S) :=
  (family_localization S).infinity

variable {S}
theorem bundle_total_weak {M N : Bundle S} (f : M.Hom N) (h : (bundles S).weak f) :
    WeakMap f.val := by
  have w := (sections_iff f).mpr h
  have d : KanTest ((eval M.map).thenMap f.val) := KanTest.comp ((weakMap_iff _).mp (diagonal_weak (send f).val
    (fun m => (weakMap_iff _).mpr (KanTest.of_equiv (w m)))))
    (KanTest.of_equiv (evaluation_equiv N.map))
  apply (weakMap_iff f.val).mpr
  exact fun {_} l => KanTest.cancel_left (KanTest.of_equiv (evaluation_equiv M.map)) d l

theorem bundle_weak_kan (k : KanObject S) {M N : Bundle S} (f : M.Hom N) :
    (bundles S).weak f ↔ WeakMap f.val := by
  refine ⟨bundle_total_weak f,fun h x => ?_⟩
  have w := KanTest.detect ((weakMap_iff _).mp h)
    (KanFibration.domain M.kan k) (KanFibration.domain N.kan k)
  exact Over.equiv _ _ (f := f.val) (g := identity S)
    (fun t => congrArg (fun p => Map.app p t) f.property) rfl M.kan N.kan k k w
    ⟨identity _,.refl _,.refl _⟩

end Total
end
end WeakUnits.Theta.Bisimplex
