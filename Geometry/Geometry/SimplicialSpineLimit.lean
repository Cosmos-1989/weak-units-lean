module
public import Geometry.TamsamaniBaseCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

@[expose] public section

/-! # The composable-string diagram of a simplicial object -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]

/-- Record all vertices, all consecutive edges, and both incidences
of each edge. This includes lengths zero and one. -/
def line (m : ℕ) : MulticospanShape where
  L := Fin (m+1) ⊕ Fin m
  R := Fin m × Fin 2
  fst j := Sum.inr j.1
  snd j := Sum.inl ((spineEdge j.1).app j.2)

def diagram (U : SimplicialObject C) (m : ℕ) : MulticospanIndex (line m) C where
  left j := U.obj (Sum.elim (fun _ => op ⦋0⦌) (fun _ => op ⦋1⦌) j)
  right _ := U.obj (op ⦋0⦌)
  fst j := U.map (Large.simplex (Delta.point j.2)).op
  snd _ := 𝟙 _

abbrev Strings (U : SimplicialObject C) (m : ℕ) := Multifork (diagram U m)

def restriction (U : SimplicialObject C) (m : ℕ) :
    ∀ i : (line m).L, U.obj (op ⦋m⦌) ⟶ (diagram U m).left i := by
  rintro (j|j)
  · exact U.map (Large.simplex (Delta.point j)).op
  exact U.map (Large.simplex (spineEdge j)).op

def cone (U : SimplicialObject C) (m : ℕ) : Strings U m :=
  Multifork.ofι (diagram U m) (U.obj (op ⦋m⦌)) (restriction U m) (by
    intro j
    change U.map (Large.simplex (spineEdge j.1)).op ≫
      U.map (Large.simplex (Delta.point j.2)).op =
      U.map (Large.simplex (Delta.point ((spineEdge j.1).app j.2))).op ≫ 𝟙 _
    rw [← U.map_comp,Category.comp_id]
    rfl)

namespace Strings
variable {U : SimplicialObject C} (L : Strings U m)

def point (j : Fin (m+1)) : L.pt ⟶ U.obj (op ⦋0⦌) := L.ι (Sum.inl j)
def edge (j : Fin m) : L.pt ⟶ U.obj (op ⦋1⦌) := L.ι (Sum.inr j)

theorem incidence (j : Fin m) (b : Fin 2) :
    edge L j ≫ U.map (Large.simplex (Delta.point b)).op = point L ((spineEdge j).app b) :=
  (L.condition (j,b)).trans (Category.comp_id _)

end Strings

abbrev stringRow (A : Rows (n+1)) (m : ℕ) :=
  atZero (Recursive.strings (expand A) m)

abbrev series (A : Rows (n+1)) := (layers n).obj A

theorem restriction_apply {j k : ℕ} (s : Delta j k) (p : (Axis n)ᵒᵖ)
    (x : ((series A).obj (op ⦋k⦌)).obj p) :
    ((series A).map (Large.simplex s).op).app p x =
      (expand A).res (join s (Op.ident p.unop)) (Delta.ident 0) x := rfl

end
end WeakUnits.Geometry.Multi.Iteration
