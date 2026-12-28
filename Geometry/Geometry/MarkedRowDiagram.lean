module
public import Geometry.FamilyReindex
public import Geometry.OrdinaryCategories
public import WeakUnits.MarkedTableSegal

@[expose] public section

/-! # The positive outer diagram and its natural coproduct comparison -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Rows
open Rect.Prolong.Tables
open Family (completedAt)
variable {m l k : ℕ} (F : J → PositiveDiagram n) {q : I → I → J}
  (D : MarkedTable (Family.tags F) q)

abbrev OuterIndex := Categories.Object Row.ord

abbrev indices (q : I → I → J) (m : ℕ) :
    ∀ _ : Names I m, Fin m → J := entry q

abbrev terms (q : I → I → J) (m : ℕ) := marked F (indices q m)

def arrow (u : Face l m) (z : Names I m) :
    terms F q m z ⟶ terms F q l (sub z u) := D.cut u z

def restrict (u : Face l m) :
    Family.union (terms F q m) ⟶ Family.union (terms F q l) :=
  Family.move (F := terms F q m) (G := terms F q l) (fun z => sub z u) (arrow F D u)

def splitMap (u : Face l m) :
    ∐ completedAt (terms F q m) ⟶ ∐ completedAt (terms F q l) :=
  Family.mapped (F := terms F q m) (G := terms F q l) (fun z => sub z u) (arrow F D u)

theorem arrow_id :
    arrow F D (Row.ord.one m) = (fun z => 𝟙 (terms F q m z)) :=
  funext D.ident

theorem arrow_comp (u : Face l m) (v : Face k l) :
    (fun z => arrow F D u z ≫ arrow F D v (sub z u)) = arrow F D (Row.ord.mul v u) :=
  funext (D.comp v u)

def source : OuterIndexᵒᵖ ⥤ PositiveDiagram n where
  obj m := Family.union (terms F q m.unop.val)
  map u := restrict F D u.unop
  map_id m := by
    change restrict F D (Row.ord.one m.unop.val) = _
    dsimp only [restrict]
    erw [arrow_id (m := m.unop.val) F D]
    exact Family.move_id _
  map_comp u v := by
    dsimp only [restrict]
    rw [Family.move_comp]
    exact (congrArg (Family.move (F := _) (G := _) _) (arrow_comp F D u.unop v.unop)).symm

def splitDiagram : OuterIndexᵒᵖ ⥤ Full (theta n) where
  obj m := ∐ completedAt (terms F q m.unop.val)
  map u := splitMap F D u.unop
  map_id m := by
    change splitMap F D (Row.ord.one m.unop.val) = _
    dsimp only [splitMap]
    erw [arrow_id (m := m.unop.val) F D]
    exact Family.mapped_id _
  map_comp u v := by
    dsimp only [splitMap]
    rw [Family.mapped_comp]
    exact (congrArg (Family.mapped (F := _) (G := _) _) (arrow_comp F D u.unop v.unop)).symm

def comparison : splitDiagram F D ⟶ source F D ⋙ realization n where
  app m := first F (indices q m.unop.val)
  naturality _ _ u := Family.natural (F := terms F q _) (G := terms F q _)
    (fun z => sub z u.unop) (arrow F D u.unop)

theorem comparison_weak (m : OuterIndexᵒᵖ) : pointwise _ ((comparison F D).app m) :=
  first_weak F (indices q m.unop.val)

end Rows

end
end WeakUnits.Geometry.Sites.MarkedCompletion
