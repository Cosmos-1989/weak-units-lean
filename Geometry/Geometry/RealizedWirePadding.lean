module
public import Geometry.RealizedStringSquare

@[expose] public section

/-! # Occurrence erasure, realization and strict decrease in the same construction -/
namespace WeakUnits.Geometry.IntervalWords
open CategoryTheory Opposite
open scoped Simplicial
open Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (presentations)
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Panel Cells.Plane.Tiling
open Cells.Plane.Band Cells.Plane.Ribbon Cells.Plane.PathCode Cells.Plane.Paths
open Cells.Plane.Tiling.Wires
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x : Tile G} {p : Alphabet.Word (two G)}
noncomputable section
theorem real_conclusion {f : Subst G (Adjoin G)}
    (s : Seamless x) (h : conclusion x f) :
    (realize (Bar.induced (Term.change f.nerve (disk x)))).hom.Nullhomotopic ∧
    ∀ q, Term.Factor (pureNerve (two (Adjoin G))) q (f.word (disk x)) →
      decrease (widths E) x (readDisk q) := by
  obtain ⟨_,v,_,_,b,c,u⟩ := h
  refine ⟨contraction (p := disk x) (f := f) s v u,fun q z => ?_⟩
  exact b _ (Fragment.factor z)
    (fun e => Nat.ne_of_lt (Fragment.less z) (congrArg area e))

theorem across_names {K : (paths E).Ends → Type} {t : ∀ w, K w → G w}
    {y : Tile K} {j : StringOf x → StringOf y} {f : Subst K (Adjoin K)}
    (q : Backwards x y t j) (v : conclusion y f) :
    ∃ (i : Pasting.SimpIso (stringNerve x) (stringNerve y)) (e : (Subst.rename t).act y = x),
      i.to = Bar.induced (stringMap q.1) ∧ i.inv = Bar.induced (stringMap (changeOrdered e)) ∧
      (realize (i.to.thenMap (Bar.induced (substitute f y)))).hom.Nullhomotopic := by
  obtain ⟨i,e,a,b⟩ := name_iso q
  obtain ⟨_,u⟩ := v.2.2.2.2.2
  refine ⟨i,e,a,b,?_⟩
  rw [a]
  exact interval_contraction (u.pre q.1)

end
end WeakUnits.Geometry.IntervalWords
