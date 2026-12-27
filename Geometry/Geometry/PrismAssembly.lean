module
public import Geometry.PrismBoundary

@[expose] public section

/-! # The special cylinder lift over a positive-dimensional simplex -/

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

theorem all (t : Delta k 1) (s : Delta k m) : Region 0 t s :=
  .inr fun _ _ => Nat.zero_le _

def finish (a : Patch X m 0) : Δ[1] ⊗ Δ[m] ⟶ X where
  app _ := ↾fun v => a.app _ _ (all (decode v.1) (decode v.2))
  naturality b c f := by
    apply ConcreteCategory.hom_ext
    intro x
    have e := a.nat (delta f.unop) _ _ (all (decode x.1) (decode x.2))
    unfold cut at e
    rw [Large.simplex_delta] at e
    exact e

def atPoint (p : Δ[1] ⊗ Y ⟶ X) (x : Y _⦋0⦌) : X _⦋1⦌ :=
  p.app (op ⦋1⦌) (encode (Delta.ident 1),Y.σ 0 x)

def Good (p : Δ[1] ⊗ Y ⟶ X) := ∀ x, IsoEdge (X := X) (atPoint p x)

theorem Good.pull {f : Δ[1] ⊗ Y ⟶ X} (h : Good f) (i : Z ⟶ Y) :
    Good (Δ[1] ◁ i ≫ f) := by
  intro z
  have t : atPoint (Δ[1] ◁ i ≫ f) z = atPoint f (i.app _ z) :=
    congrArg (f.app _) (Prod.ext rfl (SSet.σ_naturality_apply i 0 z))
  rw [t]
  exact h _

variable {f : Δ[1] ⊗ (∂Δ[m] : SSet.{u}) ⟶ X} {g : Δ[m] ⟶ X}

theorem finish_side {a : Patch X m 0} (e : endAt _ 0 ≫ f = ∂Δ[m].ι ≫ g)
    (h : Extends (initial f g e) a) : Δ[1] ◁ ∂Δ[m].ι ≫ finish a = f := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro x
  have c := h (decode x.1) (decode x.2.val) (.inl (on_side x.2)) (all _ _)
  refine c.symm.trans ((combine_side f g (t := decode x.1) (on_side x.2)).trans ?_)
  exact congrArg (f.app _) (Prod.ext (Large.encode_decode x.1) (Subtype.ext (Large.encode_decode x.2.val)))

theorem finish_start {a : Patch X m 0} (e : endAt _ 0 ≫ f = ∂Δ[m].ι ≫ g)
    (h : Extends (initial f g e) a) : endAt _ 0 ≫ finish a = g := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro x
  have c := h (stamp 0 _) (decode x) (.inr (by intro j u; exact (by cases u))) (all _ _)
  exact c.symm.trans ((combine_start f g e _).trans (congrArg (g.app _) (Large.encode_decode _)))

theorem constant_misses (j : Fin (n+2)) (k : ℕ) :
    ¬ Function.Surjective ((Delta.drop k).comp (Delta.point j)).app := by
  intro h
  obtain ⟨i,t⟩ := h 0
  obtain ⟨l,s⟩ := h 1
  exact (show (0 : Fin (n+2)) ≠ 1 by simp) (t.symm.trans s)

theorem extend [X.Quasicategory] (f : Δ[1] ⊗ (∂Δ[n+1] : SSet.{u}) ⟶ X) (g : Δ[n+1] ⟶ X)
    (e : endAt _ 0 ≫ f = ∂Δ[n+1].ι ≫ g) (u : Good f) :
    ∃ F : Δ[1] ⊗ Δ[n+1] ⟶ X, endAt _ 0 ≫ F = g ∧ Δ[1] ◁ ∂Δ[n+1].ι ≫ F = f ∧ Good F := by
  let a := initial f g e
  have b : IsoEdge (X := X) (a.app _ _ (on_boundary 0 _)) := by
    let y : (∂Δ[n+1] : SSet.{u}) _⦋0⦌ :=
      side _ (constant_misses (0 : Fin (n+2)) 0)
    have h : a.app _ _ (on_boundary 0 _) = atPoint f y :=
      combine_side f g (constant_misses 0 1)
    rw [h]
    exact u _
  obtain ⟨c,w⟩ := prism a b
  have s := finish_side e w
  refine ⟨finish c,finish_start e w,s,?_⟩
  intro x
  have h : x ∈ ∂Δ[n+1].obj (op ⦋0⦌) := by
    rw [← Large.encode_decode x]
    apply has_side
    have t := Delta.from_zero (decode x)
    rw [t]
    exact constant_misses _ 0
  rw [← s] at u
  exact u ⟨x,h⟩

end Prism
end
end WeakUnits.Geometry.Joyal
