module
public import Geometry.PrismJoin
public import WeakUnits.OmittedVertex

@[expose] public section

/-! # The first edge of the last outer horn in the prism -/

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

open Rezk.Kan.Rows (skip)
open Rezk.Kan.MG.Repeat (cross dup_cross)
open Rezk.Kan.MG.Tile (tick_cross)

theorem first_cut (x : X _⦋m+1⦌) :
    firstTwo X x = cut X (cross (0 : Fin (m+1))) x := by
  induction m with
  | zero =>
    rw [show cross (0 : Fin 1) = Delta.ident 1 from Delta.ext (by decide),cut_id]
    rfl
  | succ m ih =>
    rw [firstTwo,ih,← cut_face,cut_comp]
    apply congrArg (fun d => cut X d x)
    apply Delta.ext
    intro i
    apply Fin.ext
    simp only [Delta.comp,cross,skip,Fin.val_zero,zero_add,Fin.val_last]
    split <;> omega

def vertical (j : Fin (m+1)) := (Delta.drop 1).comp (Delta.point j)

theorem on_boundary (j : Fin (m+2)) (r : ℕ) :
    Region r (Delta.ident 1) (vertical j) := by
  left
  intro h
  obtain ⟨i,t⟩ := h 0
  obtain ⟨k,s⟩ := h 1
  exact (show (0 : Fin (m+2)) ≠ 1 by simp) (t.symm.trans s)

theorem read_rim (a : Patch X m (j.val+1)) (b : Fin (m+2)) (h : b ≠ j.castSucc) :
    read (a.rim (j := j)) b h =
      a.app _ _ (old_of_miss j (skip b) b h (fun i r =>
        Rezk.Kan.MG.Inner.skip_ne b i (congrArg Fin.val r))) := by
  unfold read
  rw [SSet.yonedaEquiv_comp,horn.yonedaEquiv_ι]
  have r : decode (SSet.horn.face.{u} j.castSucc b h).val = skip b := by
    have l := congrArg (Large.delta (a := ⦋m⦌) (b := ⦋m+1⦌))
      (Alternating.simplex_skip b).symm
    exact l
  change a.app ((decode (SSet.horn.face.{u} j.castSucc b h).val).comp _) _ _ = _
  simp only [r]

theorem Patch.equal (a : Patch X m r) {t u : Delta k 1} {s v : Delta k m}
    {h : Region r t s} {p : Region r u v} (e : t = u) (f : s = v) :
    a.app t s h = a.app u v p := by subst u v; rfl

theorem leading_patch (a : Patch X (n+1) 1) :
    firstTwo X (baseFace (i := (0 : Fin (n+2)))
      (read (a.rim (j := (0 : Fin (n+2)))))) =
    a.app _ _ (on_boundary 0 _) := by
  unfold baseFace
  erw [read_rim, first_cut, ← a.nat]
  have c : (cross (0 : Fin (n+1))).comp (skip (Fin.last (n+2))) =
      cross (0 : Fin (n+2)) := by
    apply Delta.ext
    intro i
    apply Fin.ext
    simp only [Delta.comp,cross,skip,Fin.val_zero,zero_add,Fin.val_last]
    split <;> omega
  exact a.equal
    ((congrArg (fun d : Delta 1 (n+2) => d.comp (tickAt 0)) c).trans (tick_cross 0))
    ((congrArg (fun d : Delta 1 (n+2) => d.comp (dup 0)) c).trans (dup_cross 0))

theorem prism [X.Quasicategory] (a : Patch X (n+1) (n+2))
    (h : IsoEdge (X := X) (a.app _ _ (on_boundary 0 _))) :
    ∃ b : Patch X (n+1) 0, Extends a b := by
  obtain ⟨v,e⟩ := before_zero a (r := 1) le_rfl (by omega)
  have t : Leading (read (v.rim (j := (0 : Fin (n+2))))) := by
    have q := (leading_patch v).trans (e _ _ (on_boundary 0 _) (on_boundary 0 _)).symm
    exact (congrArg (IsoEdge (X := X)) q).mpr h
  obtain ⟨g,b⟩ := fillSpecial _ t
  obtain ⟨w⟩ := from_lift (j := (0 : Fin (n+2))) v g b
  exact ⟨w.join,e.trans (l := 0) w.extends_old (by omega)⟩

end Prism
end
end WeakUnits.Geometry.Joyal
