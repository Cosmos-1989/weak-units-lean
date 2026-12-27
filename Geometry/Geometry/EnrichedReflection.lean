module
public import Geometry.DiagramKan
public import WeakUnits.LocalizationMapping

@[expose] public section

/-! # Complete Segal reflection with arbitrary Mathlib simplicial parameters -/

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

def RLP {K L : SSet.{u}} (f : K ⟶ L) := (MorphismProperty.monomorphisms SSet.{u}).rlp f

theorem of_inverse {M N : Space.{u} 0} (f : Tamsamani.Hom M N) (g : Tamsamani.Hom N M)
    (l : f.comp g = .id M) (r : g.comp f = .id N) : Trivial f := by
  intro t _ a b e
  exact ⟨b.comp g,(congrArg (fun h => Tamsamani.Hom.comp h g) e.symm).trans
    (congrArg (Tamsamani.Hom.comp a) l),congrArg (Tamsamani.Hom.comp b) r⟩

def raiseMaps (X : Space.{1} 1) (D : Diagram.{1}) :
    Large.nerve (MapSpace X (read D)) ≅ Mapping (write X) D where
  hom := Large.induced (restrict (retract X) (read D))
  inv := Large.induced (restrict (unit X) (read D))
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem rlp (f : D ⟶ E) (H : Diagram.{1}) :
    RLP (pre f H) ↔ Trivial (restrict (readMap f) (read H)) :=
  Large.trivial_iff.symm

theorem on_write {f : Tamsamani.Hom P Q} (d : Trivial (restrict f (read D))) :
    RLP (pre (induced f) D) :=
  (rlp _ _).mpr (Rezk.Kan.MG.compose_trivial
    (of_inverse (restrict (unit Q) (read D)) (restrict (retract Q) (read D)) rfl rfl)
    (Rezk.Kan.MG.compose_trivial d
      (of_inverse (restrict (retract P) (read D)) (restrict (unit P) (read D)) rfl rfl)))

abbrev reflection (D : Diagram.{1}) := write (completion (read D))

def insert (D : Diagram.{1}) : D ⟶ reflection D :=
  (counit D).inv ≫ induced (Rezk.Kan.CSS.unit _)

theorem reflected (D : Diagram.{1}) : Complete (reflection D) :=
  (complete_iff _).mpr (Rezk.Kan.CSS.complete _)

theorem isomorphism_rlp (e : D ≅ E) (H : Diagram.{1}) : RLP (pre e.hom H) := by
  apply (rlp _ _).mpr
  refine of_inverse _ (restrict (readMap e.inv) (read H)) ?_ ?_
  · exact congrArg (fun g => restrict (readMap g) (read H)) e.inv_hom_id
  exact congrArg (fun g => restrict (readMap g) (read H)) e.hom_inv_id

theorem rlp_comp {f : D ⟶ E} {g : E ⟶ H} {T : Diagram.{1}}
    (h : RLP (pre f T)) (k : RLP (pre g T)) : RLP (pre (f ≫ g) T) :=
  (rlp _ _).mpr (Rezk.Kan.MG.compose_trivial ((rlp _ _).mp k) ((rlp _ _).mp h))

theorem universal (D : Diagram.{1}) (e : Complete E) : RLP (pre (insert D) E) :=
  rlp_comp (isomorphism_rlp (counit D).symm E)
    (on_write (Rezk.Kan.CSS.universal _ e))

end
end WeakUnits.Geometry.Bisimplicial
