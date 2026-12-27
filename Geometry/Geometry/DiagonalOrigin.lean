module
public import Geometry.DiagonalParameters
public import Geometry.IntervalExtension

@[expose] public section

/-! # A fixed object in the walking isomorphism and vertical isomorphisms at its two ends -/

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

variable {A B C : Space.{0} 1} {X Y Z : SSet.{1}} {p : X ⟶ Y}
open Rezk.Kan.CSS (row spine walking origin)
open Rezk.Kan.MG.Inner (horn)

variable {T L : Space.{0} 0} {U : Part T}
open Rezk.Kan.MG.Universal (Param tensorMap Extension)
open Large (lifted)

open SimplicialHo (interval Related atBit)

def atOrigin (K : SSet.{1}) : K ⟶ diag origin.obj ⊗ K where
  app _ := ↾fun z => (⟨⟨fun _ => 0,fun _ => rfl⟩⟩,z)
  naturality _ _ _ := rfl

theorem at_origin (K : SSet.{1}) :
    atOrigin K ≫ onDiag (incl origin) ▷ K = atBit K 0 := rfl

theorem origin_inj {K : SSet.{1}} {f g : diag origin.obj ⊗ K ⟶ X}
    (h : atOrigin K ≫ f = atOrigin K ≫ g) : f = g := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨⟨i,s⟩⟩,z⟩
  have w : i = fun _ => 0 := funext s
  subst i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h k) z

theorem origin_square {a : diag walking ⊗ lifted U.obj ⟶ X}
    {b : diag origin.obj ⊗ lifted T ⟶ X}
    (e : onDiag (incl origin) ▷ lifted U.obj ≫ a = diag origin.obj ◁ part U ≫ b) :
    atBit _ 0 ≫ a = part U ≫ atOrigin _ ≫ b :=
  congrArg (atOrigin (lifted U.obj) ≫ ·) e

theorem at_both {t : interval ⊗ Y ⟶ X} {e : Y _⦋1⦌}
    (h : IsoEdge (X := X) ((atBit _ 0 ≫ t).app _ e)) (j : Fin 2) :
    IsoEdge (X := X) ((atBit _ j ≫ t).app _ e) := by
  fin_cases j
  · exact h
  exact (Joyal.related_iff_isoEdge (show Related (atBit _ 0 ≫ t) (atBit _ 1 ≫ t) from
    ⟨t,rfl,rfl⟩) e).mp h

theorem vertical_walking {t : diag walking ⊗ lifted T ⟶ X}
    (h : Vertical (onDiag (incl origin) ▷ lifted T ≫ t)) : Vertical t := by
  intro z y
  have e : z = fun _ => z 0 := funext fun i =>
    congrArg z (Subsingleton.elim (α := Fin 1) _ _)
  have b := at_both (t := t) (e := y) (h ⟨fun _ => 0,fun _ => rfl⟩ y) (z 0)
  rw [e]
  exact b

theorem vertical_origin [X.Quasicategory] : VerticalExtension (incl origin) X := by
  intro T U a b e _ h
  obtain ⟨t,v,w⟩ := Joyal.interval_start _ a _ (origin_square e)
  have l : onDiag (incl origin) ▷ lifted T ≫ t = b := origin_inj v
  exact ⟨t,w,l,vertical_walking (by rw [l]; exact h)⟩

end
end WeakUnits.Geometry.Rectangular
