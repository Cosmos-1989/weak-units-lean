module
public import Geometry.AlternatingStep

@[expose] public section

/-! # The union of the alternating skeleta gives an actual simplicial map -/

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
variable {g : interval ⟶ Y} {e : X _⦋1⦌}

structure Tower (p : X ⟶ Y) (g : interval ⟶ Y) (e : X _⦋1⦌) where
  stage : ∀ n, Stage p g e n
  last : ∀ n, X.δ (Fin.last _) (stage (n+1)).val = (stage n).val

def assemble [X.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    (h : IsoEdge (X := X) e) (u : p.app _ e = g.app _ (zig 1)) : Tower p g e :=
  let t : ∀ n, Stage p g e n := Nat.rec (initial u) (fun _ s => (s.step h).choose)
  ⟨t,fun n => ((t n).step h).choose_spec⟩

def widen (s : Delta k m) : Delta k (m+1) :=
  ⟨fun i => (s.app i).castSucc,fun _ _ h => Fin.castSucc_le_castSucc_iff.mpr (s.mono _ _ h)⟩

variable (v : Tower p g e)

theorem Tower.widen (t : Delta k (n+1)) :
    cut X (Alternating.widen t) (v.stage (n+1)).val = cut X t (v.stage n).val := by
  have eq : Alternating.widen t = t.comp (skip (Fin.last _)) := by
    apply Delta.ext
    intro j
    apply Fin.ext
    change (t.app j).val = if (t.app j).val < n+2 then (t.app j).val else (t.app j).val+1
    rw [ite_eq_left (t.app j).isLt]
  rw [eq,← cut_comp,cut_face,v.last]

theorem Tower.ordered (h : m ≤ n) (s : Delta k (m+1)) (t : Delta k (n+1))
    (a : Same s t) :
    cut X s (v.stage m).val = cut X t (v.stage n).val := by
  induction h with
  | refl => exact (v.stage m).consistent s t a
  | @step n h ih =>
    have r : m ≤ n := h
    obtain ⟨b,d⟩ : ∃ b : Delta k (n+1), Same s b := by
      let b : Delta k (n+1) :=
        ⟨fun i => ⟨(s.app i).val, by omega⟩,fun _ _ c => s.mono _ _ c⟩
      exact ⟨b,fun _ => rfl⟩
    exact (ih _ d).trans ((v.widen b).symm.trans
      ((v.stage (n+1)).consistent _ _ fun i => (d i).symm.trans (a i)))

theorem Tower.agree (s : Delta k (m+1)) (t : Delta k (n+1)) (a : Same s t) :
    cut X s (v.stage m).val = cut X t (v.stage n).val := by
  rcases le_total m n with h|h
  · exact v.ordered h s t a
  exact (v.ordered h t s fun i => (a i).symm).symm

def Tower.val (x : interval.{u} _⦋k⦌) : X _⦋k⦌ :=
  cut X (rank x.down) (v.stage (2*k+1)).val

theorem Tower.eval (s : Delta k (n+1)) :
    v.val (cut interval s (zig _)) = cut X s (v.stage n).val := by
  apply v.agree
  intro j
  change (2*j.val+(s.app j).val%2)%2 = (s.app j).val%2
  omega

def Tower.map : interval ⟶ X where
  app _ := ↾fun x => v.val x
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro x
    let d := delta f.unop
    change v.val (interval.map f x) = X.map f (v.val x)
    have eq : f = (simplex d).op := congrArg Quiver.Hom.op (Large.simplex_delta f.unop).symm
    rw [eq]
    change v.val (cut interval d x) = cut X d (v.val x)
    have u := v.eval (n := 2*a.unop.len+1) (d.comp (rank x.down))
    rw [← cut_comp,cut_rank,← cut_comp] at u
    exact u

theorem Tower.commutes : v.map ≫ p = g := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro x
  change p.app _ (v.val x) = _
  rw [Tower.val,cut_map,Stage.over,← cut_map,cut_rank]

theorem Tower.begins : v.map.app _ (zig 1) = e := by
  refine Eq.trans ?_ ((cut_id _).trans (v.stage 0).begins)
  exact (congrArg v.val (cut_id (zig 1)).symm).trans (v.eval (n := 0) (Delta.ident 1))

end Alternating
end
end WeakUnits.Geometry.Joyal
