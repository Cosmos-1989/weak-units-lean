module
public import Geometry.SemisimplicialNerves
public import Geometry.SimplicialSpineLimit
public import WeakUnits.RowSpineUniversal

@[expose] public section

/-! # The spine incidence diagram of a semisimplicial strict model in the lower source -/
namespace WeakUnits.Geometry.GlobularRows.Spine
open CategoryTheory Opposite Limits Sites Theta Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion.Rows (OuterIndex)
open ModelFor.Horizontal (atLevel alongFace)
open Cells.Native.Globular (Arrow)
open Unital.Blocks (pick)
open Unital.Extension.Pin (unitStep)
open Tamsamani.Transfer (spineEdge)
open Multi.Iteration (line)
noncomputable section
variable {n m : ℕ} {X : Source (n+1)}
abbrev level (X : Source (n+1)) (m : ℕ) : Source n :=
  ((semisimplicial n).obj X).obj (op ⟨m⟩)

def index (X : Source (n+1)) (m : ℕ) : MulticospanIndex (line m) (Source n) where
  left j := level X (Sum.elim (fun _ => 0) (fun _ => 1) j)
  right _ := level X 0
  fst i := alongFace X.val (pick i.2)
  snd _ := 𝟙 _

abbrev Strings (X : Source (n+1)) (m : ℕ) := Multifork (index X m)

def restriction (X : Source (n+1)) (m : ℕ) :
    ∀ j : (line m).L, level X m ⟶ (index X m).left j := by
  rintro (i|i)
  · exact alongFace X.val (pick i)
  · exact alongFace X.val (unitStep i)

def cone (X : Source (n+1)) (m : ℕ) : Strings X m :=
  Multifork.ofι (index X m) (level X m) (restriction X m) (by
    rintro ⟨i,j⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (ModelFor.Horizontal.comp_face X.val (pick (0 : Fin 2)) (unitStep i)).trans
        (Category.comp_id (restriction X m (.inl i.castSucc))).symm
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      exact (ModelFor.Horizontal.comp_face X.val (pick (1 : Fin 2)) (unitStep i)).trans
        (Category.comp_id (restriction X m (.inl i.succ))).symm)

variable (S : Strings X m)
def vertex (i : Fin (m+1)) : S.pt ⟶ level X 0 := S.ι (.inl i)
def edge (i : Fin m) : S.pt ⟶ level X 1 := S.ι (.inr i)

theorem incidence (i : Fin m) (j : Fin 2) :
    edge S i ≫ (index X m).fst (i,j) = vertex S ((spineEdge i).app j) :=
  (S.condition (i,j)).trans (Category.comp_id _)

end
end WeakUnits.Geometry.GlobularRows.Spine
