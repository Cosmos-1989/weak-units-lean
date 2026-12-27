module
public import Geometry.PrismFirstEdge

@[expose] public section

/-! # Initial data on the bottom and sides of a simplicial cylinder -/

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

open Rezk.Kan.MG.Repeat (cross dup_cross)
open Rezk.Kan.MG.Tile (tick_cross)

open MonoidalCategory

def stamp (i : Fin 2) (k : ℕ) := (Delta.drop k).comp (Delta.point i)

def endAt (X : SSet.{u}) (i : Fin 2) : X ⟶ Δ[1] ⊗ X where
  app k := ↾fun x => (encode (stamp i _),x)
  naturality a b f := by apply ConcreteCategory.hom_ext; intro; rfl

theorem end_map (p : X ⟶ Y) (i : Fin 2) :
    endAt X i ≫ Δ[1] ◁ p = p ≫ endAt Y i := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro
  rfl

theorem has_side (h : ¬ Function.Surjective s.app) :
    encode.{u} s ∈ ∂Δ[m].obj (op ⦋k⦌) := by
  rw [mem_boundary_iff_notMem_range]
  exact not_forall.mp h

theorem on_side (x : (∂Δ[m] : SSet.{u}) _⦋k⦌) :
    ¬ Function.Surjective (decode x.val).app := by
  obtain ⟨j,h⟩ := (mem_boundary_iff_notMem_range x.val).mp x.property
  exact fun u => h (u j)

def side (s : Delta k m) (h : ¬ Function.Surjective s.app) : (∂Δ[m] : SSet.{u}) _⦋k⦌ :=
  ⟨encode s,has_side h⟩

theorem start_time (h : Above (m+1) t s) : t = stamp 0 k := by
  apply Delta.ext
  intro i
  have u := h i
  apply Fin.ext
  change (t.app i).val = 0
  omega

variable (f : Δ[1] ⊗ (∂Δ[m] : SSet.{u}) ⟶ X) (g : Δ[m] ⟶ X)

open Classical in
def combine (t : Delta k 1) (s : Delta k m) : X _⦋k⦌ :=
  if h : ¬ Function.Surjective s.app then f.app _ (encode t,side s h)
  else g.app _ (encode s)

theorem combine_side (h : ¬ Function.Surjective s.app) :
    combine f g t s = f.app _ (encode t,side s h) := by
  rw [combine,dite_eq_left h]

theorem combine_start (e : endAt _ 0 ≫ f = ∂Δ[m].ι ≫ g) (s : Delta k m) :
    combine f g (stamp 0 _) s = g.app _ (encode s) := by
  unfold combine
  split
  · rename_i h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) (side s h)
  rfl

def initial (e : endAt _ 0 ≫ f = ∂Δ[m].ι ≫ g) : Patch X m (m+1) where
  app t s _ := combine f g t s
  nat d t s h := by
    rcases h with h|h
    · have u : ¬ Function.Surjective (d.comp s).app :=
        fun v => h fun b => ⟨_,(v b).choose_spec⟩
      rw [combine_side _ _ u,combine_side _ _ h]
      let x : (Δ[1] ⊗ (∂Δ[m] : SSet.{u}) : SSet.{u}) _⦋_⦌ := (encode t,side s h)
      have r := ConcreteCategory.congr_hom (f.naturality (simplex d).op) x
      exact r
    rw [start_time h,combine_start _ _ e]
    change combine f g (stamp 0 _) _ = _
    rw [combine_start _ _ e]
    exact ConcreteCategory.congr_hom (g.naturality (simplex d).op) (encode s)

end Prism
end
end WeakUnits.Geometry.Joyal
