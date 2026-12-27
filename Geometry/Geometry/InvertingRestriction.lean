module
public import Geometry.QuasiUniversalProperty

@[expose] public section

/-! # Functorial restriction on full subcategories of inverting diagrams -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open MonoidalClosed

abbrev originalMap (F : RelFun C D) : original C ⟶ original D :=
  CategoryTheory.nerveMap (localizer F).functor

theorem carries (F : RelFun C D) (x : (original C) _⦋1⦌) (h : marked C x) :
    marked D ((originalMap F).app _ x) := F.weak _ h

def markedPull (F : RelFun C D) (T : SSet.{1}) :
    markedFunctors D T ⟶ markedFunctors C T := by
  refine Joyal.fullLift (Joyal.Marked.inclusion (marked D) T ≫ (pre (originalMap F)).app T) ?_
  intro z
  have h : Joyal.Marked.selected (marked D) T z.val := Joyal.full_at z
  let u := (Joyal.vertices (original D) T).symm z.val
  have e : Joyal.vertices _ _ u = z.val := (Joyal.vertices _ _).apply_symm_apply z.val
  change Joyal.Marked.selected (marked C) T (((pre (originalMap F)).app T).app _ z.val)
  rw [← e,Joyal.vertices_pre,Joyal.Marked.vertex]
  exact fun x v => h _ (carries F x v)

theorem markedPull_inclusion (F : RelFun C D) (T : SSet.{1}) :
    markedPull F T ≫ Joyal.Marked.inclusion (marked C) T =
      Joyal.Marked.inclusion (marked D) T ≫ (pre (originalMap F)).app T := rfl

variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

theorem marked_square (F : RelFun C D) (T : SSet.{1}) :
    restrictQuasi D T ≫ markedPull F T =
      (pre (inducedQuasi F)).app T ≫ restrictQuasi C T := by
  apply (cancel_mono (Joyal.Marked.inclusion (marked C) T)).mp
  rw [Category.assoc,markedPull_inclusion,← Category.assoc,restrictQuasi_fac,
    Category.assoc,restrictQuasi_fac]
  have w := quasiUnit_natural F
  exact (by simpa only [pre_map,NatTrans.comp_app] using
    congrArg (fun t => (MonoidalClosed.pre t).app T) w.symm)

end
end WeakUnits.Geometry.Localization
