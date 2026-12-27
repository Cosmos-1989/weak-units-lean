module
public import Geometry.RectangularFibrancy
public import Geometry.RectangularSegal
public import Geometry.DiagonalOrigin
public import Geometry.DetectEquivalences

@[expose] public section

/-! # The complete Segal space of a quasicategory and its horizontal row -/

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

theorem complete (X : SSet.{1}) [X.Quasicategory] : CSS.Complete (nerve X) :=
  CSS.tests _ |>.mpr ⟨fibrant X,fun n => segal_trivial n,
    (MG.Universal.extension _).mp (extension vertical_origin)⟩

theorem sigma_drop (x : X _⦋0⦌) : cut X (Delta.drop 1) x = X.σ 0 x := by
  have a : simplex (Delta.drop 1) = SimplexCategory.σ 0 := by decide
  rw [cut,a]
  rfl

def constantGrid (x : X _⦋m⦌) : Grid X m n where
  app a _ := cut X a x
  nat d a _ := cut_comp d a x
  inv i _ := by
    change IsoEdge (X := X) (cut X ((Delta.drop 1).comp (Delta.point i)) x)
    rw [← cut_comp,sigma_drop]
    exact isoEdge_id _

def rowIso (X : SSet.{1}) : Bisimplicial.Ho.horizontal (nerve X) ≅ X where
  hom := {
    app _ := ↾fun f => f.app (Delta.ident _) (Delta.drop _)
    naturality a b d := by
      apply ConcreteCategory.hom_ext
      intro f
      have e := f.nat (delta d.unop) (Delta.ident _) (Delta.drop _)
      unfold cut at e
      rw [Large.simplex_delta] at e
      exact e.symm }
  inv := {
    app _ := ↾fun x => constantGrid x
    naturality a b d := by
      apply ConcreteCategory.hom_ext
      intro x
      apply Grid.ext
      intro k u v
      have e := cut_comp (X := X) u (delta d.unop) x
      unfold cut at e
      rw [Large.simplex_delta] at e
      exact e }
  hom_inv_id := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro f
    apply Grid.ext
    intro r a b
    rw [Delta.to_zero b]
    exact f.nat a (Delta.ident _) (Delta.drop _)
  inv_hom_id := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    exact cut_id (X := X) x

theorem rowIso_natural (p : X ⟶ Y) :
    Bisimplicial.Ho.horizontalMap (map p) ≫ (rowIso Y).hom = (rowIso X).hom ≫ p := rfl

theorem weak_iff [X.Quasicategory] (z : (nerve X).pt (1,()) 0) :
    MG.Weak (nerve X) z ↔ IsoEdge (X := X) (z.app (Delta.ident 1) (Delta.drop 1)) := by
  have h := Bisimplicial.Underlying.weak_iff (complete X)
    (Joyal.edgeOf (X := Bisimplicial.Ho.horizontal (nerve X)) z)
  change MG.Weak (nerve X) z ↔ IsoEdge (X := Bisimplicial.Ho.horizontal (nerve X)) z at h
  refine h.trans ⟨fun k => k.map (rowIso X).hom,fun k => ?_⟩
  change IsoEdge (X := X) ((rowIso X).hom.app _ z) at k
  have b := k.map (rowIso X).inv
  exact (congrArg (IsoEdge (X := Bisimplicial.Ho.horizontal (nerve X)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (rowIso X).hom_inv_id _) z)).mp b

end
end WeakUnits.Geometry.Rectangular
