module
public import Geometry.AlternatingHorn

@[expose] public section

/-! # Relative extension by an alternating simplex preserves all lower-degree identifications -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open Tamsamani (Delta)
open Large (simplex delta)
open Rezk.Kan.Rows (skip)
open Rezk.Kan.MG.Pin (Full)
open Rezk.Kan.MG.Pin.Alternating (Same rigid shorten rank)
open SimplicialHo (interval arc)
namespace Alternating
variable {k l r : ℕ}

theorem on_old {x : X _⦋n+1⦌} {z : X _⦋n+2⦌} (u : Consistent X x)
    (l : ∀ j hj, X.δ j z = rim (X := X) x j hj) {s : Delta m (n+2)}
    (d : ¬ Full s) {t : Delta m (n+1)} (k : Same s t) :
    cut X s z = cut X t x := by
  obtain ⟨j,h,w⟩ := Rezk.Kan.MG.Pin.Faces.nonfull d
  obtain ⟨r,rfl⟩ := Rezk.Kan.MG.Pin.Faces.factor j w
  have v : j ≠ 0 := Fin.ne_of_gt h
  rw [← cut_comp,cut_face,l _ v,rim,cut_comp]
  exact u _ _ fun i => (compressed_parity j v (r.app i)).symm.trans (k i)

theorem preserved {x : X _⦋n+1⦌} {z : X _⦋n+2⦌} (u : Consistent X x)
    (l : ∀ j hj, X.δ j z = rim (X := X) x j hj) : Consistent X z := by
  intro m s t h
  by_cases a : Full s
  · rw [rigid a h]
  by_cases b : Full t
  · rw [rigid b (fun i => (h i).symm)]
  obtain ⟨r,e⟩ := shorten a
  exact (on_old u l a e).trans (on_old u l b (fun i => (h i).symm.trans (e i))).symm

/-- Each stage remembers the given base diagram and the given first edge. -/
structure Stage (p : X ⟶ Y) (g : interval ⟶ Y) (e : X _⦋1⦌) (n : ℕ) where
  val : X _⦋n+1⦌
  consistent : Consistent X val
  over : p.app _ val = g.app _ (zig (n+1))
  begins : firstTwo X val = e

variable {g : interval ⟶ Y} {e : X _⦋1⦌}

def initial (r : p.app _ e = g.app _ (zig 1)) : Stage p g e 0 :=
  ⟨e,start _,r,rfl⟩

theorem Stage.step [X.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    (v : Stage p g e n) (k : IsoEdge (X := X) e) :
    ∃ w : Stage p g e (n+1), X.δ (Fin.last _) w.val = v.val := by
  have h : Leading (rim (X := X) v.val) := by
    unfold Leading
    rw [last_eq v.consistent,v.begins]
    exact k
  obtain ⟨z,t,f⟩ := special _ (rim_ok v.consistent) h _ (rim_base g v.over)
  have b : X.δ (Fin.last _) z = v.val :=
    (f _ (Fin.castSucc_ne_last (0 : Fin (n+2))).symm).trans (last_eq v.consistent)
  refine ⟨⟨z,preserved v.consistent f,t,?_⟩,b⟩
  rw [firstTwo,b,v.begins]

end Alternating
end
end WeakUnits.Geometry.Joyal
