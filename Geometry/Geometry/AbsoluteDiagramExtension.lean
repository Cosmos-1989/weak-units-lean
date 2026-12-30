module
public import Geometry.UniversalDiagramArrow

@[expose] public section

/-! # Postcomposition preserves the universal transformation -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}
open SimplicialHo
open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)
open Joyal.Marked (IsLocalization Inverts)
abbrev push (X : SSet.{1}) (t : Z ⟶ T) :
    (diagrams X Z).HomotopyCategory ⥤ (diagrams X T).HomotopyCategory :=
  mapHomotopyCategory ((ihom X).map t)

def exchange (i : X ⟶ Y) (t : Z ⟶ T) :
    pull i Z ⋙ push X t ≅ push Y t ⋙ pull i T :=
  eqToIso (by
    unfold pull push
    rw [← map_comp,← map_comp,(pre i).naturality t])

variable {a : (diagrams X Z).HomotopyCategory} {b : (diagrams Y Z).HomotopyCategory}

/-- Postcompose the original comparison along the canonical interchange. -/
def forward (i : X ⟶ Y) (α : a ⟶ (pull i Z).obj b) (t : Z ⟶ T) :
    (push X t).obj a ⟶ (pull i T).obj ((push Y t).obj b) :=
  (push X t).map α ≫ (exchange i t).hom.app b

theorem forward_resolved (α : a ⟶ (pull i Z).obj b) (s : X ⟶ X)
    (h : IsIso ((pull s Z).map α)) (t : Z ⟶ T) :
    IsIso ((pull s T).map (forward i α t)) := by
  have d : IsIso ((push X t).map ((pull s Z).map α)) := inferInstance
  have e : IsIso ((pull s T).map ((push X t).map α)) :=
    (NatIso.isIso_map_iff (exchange s t) α).mp d
  rw [forward,Functor.map_comp]
  infer_instance

/-- Absolute left extension along a localization. The test runs in the
homotopy categories of functor quasicategories, for all quasicategory targets. -/
def AbsoluteLeft (i : X ⟶ Y) (α : a ⟶ (pull i Z).obj b) : Prop :=
  ∀ (T : SSet.{1}) [T.Quasicategory] (t : Z ⟶ T)
    (c : (diagrams Y T).HomotopyCategory),
    Function.Bijective (fun p : (push Y t).obj b ⟶ c => forward i α t ≫ (pull i T).map p)

theorem Resolution.absolute (r : Resolution X) (w : r.MarkedUnit W) (l : IsLocalization W i)
    (α : a ⟶ (pull i Z).obj b) (h : IsIso ((pull r.op Z).map α)) : AbsoluteLeft i α :=
  fun _ _ t => r.universal w l _ (forward_resolved α _ h t)

end
end WeakUnits.Geometry.Joyal.Flow
