module
public import Geometry.RectangularCompletion
public import WeakUnits.DiagonalFilling
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.FundamentalGroupoid

@[expose] public section

/-! # The diagonal of a complete Segal space is a quasicategory and inverts vertical edges -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

open Rezk.Kan.Embedding (diagonal along front includeRow place sample takeRow flatten sheet spread)
open Bisimplicial.Ho (horizontal horizontalMap)
open SimplicialHo (interval atBit Related Inverses Categorical Pair)
variable {A B C : Space.{1} 1} {X Y Z : SSet.{1}} {K L : Space.{1} 0}

def wrap (A : Space.{1} 1) : Large.nerve (diagonal A) ≅ diag A where
  hom := {
    app _ := ↾fun z => ⟨z⟩
    naturality _ _ _ := rfl }
  inv := {
    app _ := ↾fun z => z.down
    naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem quasi (d : CSS.Complete A) : (diag A).Quasicategory := by
  apply Bisimplicial.Underlying.transfer (wrap A)
  constructor
  intro n i f l r
  obtain ⟨g,e⟩ := Embedding.JointHorn.fill (i := i) d l r (Large.readHorn f)
  refine ⟨Large.writeSimplex g,?_⟩
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro z
  have w := app_eq (n := 0) e (p := ()) (k := k.unop.len) ⟨decode z.val,(Large.in_horn _).mp z.property⟩
  exact (w.trans (congrArg (f.app k) (Subtype.ext (Large.encode_decode z.val)))).symm

def column (A : Space.{1} 1) : Large.nerve (layer A 0) ⟶ diag A where
  app k := ↾fun x =>
    ⟨A.res (Embedding.horizontalOp (Delta.drop k.unop.len)) (Delta.ident _) x⟩
  naturality a b d := by
    apply ConcreteCategory.hom_ext
    intro z
    let s := delta d.unop
    exact ULift.ext ((A.comp (Embedding.horizontalOp (Delta.drop b.unop.len))
      (Op.ident (MG.key 0)) (Delta.ident _) s z).trans
      (A.comp (Embedding.horizontalOp s) (Embedding.horizontalOp (Delta.drop _)) s
        (Delta.ident _) z).symm)

theorem kan_edge {T : SSet.{u}} [SSet.KanComplex T] (x : T _⦋1⦌) :
    IsoEdge (X := T) x := by
  let f := Joyal.edgeOf (X := T) x
  let v := f.invStruct
  apply (Joyal.isIso_iff f).mp
  exact ⟨SSet.HomotopyCategory.homMk v.inv,
    (SSet.HomotopyCategory.homMk_comp_homMk v.homInvId).trans
      (SSet.HomotopyCategory.homMk_id _),
    (SSet.HomotopyCategory.homMk_comp_homMk v.invHomId).trans
      (SSet.HomotopyCategory.homMk_id _)⟩

theorem vertical_iso (h : Fibrant A) (z : A.pt (0,()) 1) :
    IsoEdge (X := diag A) (vertical z) := by
  let _ := Large.kan (Rows.fibrant h 0)
  exact (kan_edge (T := Large.nerve (layer A 0)) z).map (column A)

theorem respects (h : Fibrant A) (f : diag A ⟶ X) : Respects f :=
  fun z => (vertical_iso h z).map f

end
end WeakUnits.Geometry.Rectangular
