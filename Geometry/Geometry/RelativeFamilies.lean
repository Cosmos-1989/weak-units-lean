module
public import Geometry.EnrichedReflection

@[expose] public section

/-! # Functorial reflection and relative extension of arbitrary simplicial families -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

variable {A B C : Diagram.{u}}

open MonoidalCategory
open Rezk.Kan (prod vert prodMap)
variable {K L : SSet.{u}}

open Rezk.Kan (MapSpace enclose unpack enclose_unpack unpack_enclose)

open Rezk.Kan (Fibrant Trivial restrict)
open SSet SSet.modelCategoryQuillen
open Rezk.Kan.CSS (completion)
variable {D E H : Diagram.{1}} {P Q : Space.{1} 1}

def reflector : Diagram.{1} ⥤ Diagram.{1} where
  obj := reflection
  map f := induced (Rezk.Kan.CSS.map (readMap f))
  map_id D := congrArg (fun g => induced g)
    (Rezk.Kan.Localization.identity Rezk.Kan.CSS.Tests (read D))
  map_comp f g := congrArg (fun t => induced t)
    (Rezk.Kan.Localization.compose Rezk.Kan.CSS.Tests (readMap f) (readMap g))

def inclusion : 𝟭 Diagram.{1} ⟶ reflector where
  app := insert
  naturality _ _ _ := rfl

variable {R S : SSet.{1}} {f : D ⟶ E}

theorem extension (h : RLP (pre f H)) (j : R ⟶ S) [Mono j]
    (a : tensor E R ⟶ H) (b : tensor D S ⟶ H)
    (e : tensorMap f (𝟙 R) ≫ a = tensorMap (𝟙 D) j ≫ b) :
    ∃ c : tensor E S ⟶ H,
      tensorMap (𝟙 E) j ≫ c = a ∧ tensorMap f (𝟙 S) ≫ c = b := by
  have l : HasLiftingProperty j (pre f H) := h j (by infer_instance)
  have sq : CommSq ((represent E H R).symm a) j (pre f H) ((represent D H S).symm b) := by
    constructor
    apply (represent D H R).injective
    rw [represent_pre,represent_parameter,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact e
  refine ⟨represent E H S sq.lift,?_,?_⟩
  · rw [← represent_parameter,sq.fac_left,Equiv.apply_symm_apply]
  rw [← represent_pre,sq.fac_right,Equiv.apply_symm_apply]

theorem relative (D : Diagram.{1}) (h : Complete H) (j : R ⟶ S) [Mono j]
    (a : tensor (reflection D) R ⟶ H) (b : tensor D S ⟶ H)
    (e : tensorMap (insert D) (𝟙 R) ≫ a = tensorMap (𝟙 D) j ≫ b) :
    ∃ c : tensor (reflection D) S ⟶ H,
      tensorMap (𝟙 (reflection D)) j ≫ c = a ∧ tensorMap (insert D) (𝟙 S) ≫ c = b :=
  extension (universal D h) j a b e

end
end WeakUnits.Geometry.Bisimplicial
