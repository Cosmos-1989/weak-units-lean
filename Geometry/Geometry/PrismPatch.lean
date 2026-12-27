module
public import Geometry.PrismRegion

@[expose] public section

/-! # Attaching a simplex of the interval prism relative to all earlier faces -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open Tamsamani (Delta)
open Large (simplex delta encode decode)
open Rezk.Kan.MG.Tile (Above Left divide tickAt code time_code row_code)
open Rezk.Kan.MG.Repeat (dup)
open Alternating (cut cut_comp cut_id cut_map cut_face)
namespace Prism
variable {k l r : ℕ} {t : Delta k 1} {s : Delta k m} {j : Fin (m+1)}

structure Patch (X : SSet.{u}) (m r : ℕ) where
  app : ∀ {k} (t : Delta k 1) (s : Delta k m), Region r t s → X _⦋k⦌
  nat : ∀ {k l} (d : Delta l k) (t s) (h : Region r t s),
    app (d.comp t) (d.comp s) (h.pull d) = cut X d (app t s h)

def Patch.rim (a : Patch X m (j.val+1)) : (Λ[m+1,j.castSucc] : SSet) ⟶ X where
  app b := ↾fun y => a.app ((decode y.val).comp (tickAt j)) ((decode y.val).comp (dup j))
    (by
      obtain ⟨t,u,v⟩ := (Large.in_horn y.val).mp y.property
      exact old_of_miss j _ t u v)
  naturality b c f := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨w,u,v⟩ := (Large.in_horn x.val).mp x.property
    have e := a.nat (delta f.unop) _ _ (old_of_miss j (decode x.val) w u v)
    unfold cut at e
    rw [Large.simplex_delta] at e
    exact e

structure Cell (j : Fin (m+1)) (a : Patch X m (j.val+1)) where
  val : X _⦋m+1⦌
  old : ∀ {k} (d : Delta k (m+1))
    (h : Region (j.val+1) (d.comp (tickAt j)) (d.comp (dup j))),
    cut X d val = a.app _ _ h

theorem from_lift (a : Patch X m (j.val+1)) (g : Δ[m+1] ⟶ X)
    (h : Λ[m+1,j.castSucc].ι ≫ g = a.rim (j := j)) : Nonempty (Cell j a) := by
  refine ⟨⟨yonedaEquiv g,?_⟩⟩
  intro k d w
  let x : (Λ[m+1,j.castSucc] : SSet.{u}) _⦋k⦌ :=
    ⟨encode d,(Large.in_horn _).mpr (misses_of_old j d w)⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h _) x
  exact (ConcreteCategory.congr_hom (g.naturality (simplex d).op)
    (encode (Delta.ident _))).symm.trans e

theorem inner [X.Quasicategory] (u : 0 < j) (a : Patch X m (j.val+1)) :
    Nonempty (Cell j a) := by
  obtain ⟨g,h⟩ := Quasicategory.hornFilling (i := j.castSucc)
    (Fin.castSucc_lt_castSucc_iff.mpr u) (Fin.castSucc_lt_last j) (a.rim (j := j))
  exact from_lift a g h.symm

end Prism
end
end WeakUnits.Geometry.Joyal
