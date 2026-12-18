module
public import WeakUnits.TwoPaths

@[expose] public section

/-! # Attaching the two tiles of a square in either order -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

namespace Transport
open Square (pieces)
open Repetition (ground)
variable {U V : Sub (simplex m)} {G H L : Part (board S m)}

def partialSquare (x : C.Obj) (i : Nat) : Part (board (susp x) 1) where
  has t := t.1.outer.last = t.1.outer.first ∨ Avoid i t.1.outer t.2
  stable f _ h := h.imp (fun e =>
    (constant e _ (f.outer.bound _ _)).trans (constant e _ (f.outer.bound _ _)).symm)
    (fun e _ ha => e _ (f.outer.bound _ ha))

abbrev tile (x : C.Obj) (i) (h : i ≤ 1) := Walk.shape (susp x) (path i h)
abbrev firstTile (x : C.Obj) (i) (h : i ≤ 1) := Walk.proj (susp x) (path i h)
abbrev secondTile (x : C.Obj) (i) := Walk.proj (susp x) (path (1-i) (Nat.sub_le _ _))

def innerTile (x : C.Obj) (h : i ≤ 1) :
    Attachment (rim (susp x) (side 1 i)) (partialSquare x i)
      (fun _ : Unit => yo (C := wreath C) (tile x i h)) (fun _ => pieces _) where
  atCell _ := Walk.chart (susp x) (path i h)
  old _ t := t.imp_right fun v _ ha => .inr (v _ ha)
  land _ g := by
    right
    exact (fits_iff h).mp ((path i h).hits (susp x) g)
  boundary _ g := by
    change ((g.outer.comp (firstTile x i h).outer).last = (g.outer.comp (firstTile x i h).outer).first ∨
      (side 1 i).has (g.outer.comp (path i h).y)) ↔ _
    unfold firstTile
    erw [Walk.horizontal]
    exact along h
  cover := by
    rintro A ⟨f,t⟩ b z
    exact ⟨(),Walk.contains (susp x) (path i h) f t
      ((fits_iff h).mpr (b.resolve_left fun v => z (.inl v)))⟩
  separate _ _ _ _ _ _ e := congrArg (Sigma.mk ()) (Walk.mono (susp x) (path i h) e)

def outerTile (x : C.Obj) (h : i ≤ 1) :
    Attachment (partialSquare x i) (full _)
      (fun _ : Unit => yo (C := wreath C) (tile x (1-i) (Nat.sub_le _ _)))
      (fun _ => Square.outerFace (secondTile x i)) where
  atCell _ := Walk.chart (susp x) (path (1-i) (Nat.sub_le _ _))
  old := top _
  land _ _ := trivial
  boundary _ g := by
    apply or_congr Iff.rfl
    change Avoid i (g.outer.comp (secondTile x i).outer)
      (g.outer.comp (path (1-i) (Nat.sub_le _ _)).y) ↔ _
    unfold secondTile
    erw [Walk.horizontal]
    exact across h
  cover := by
    rintro A ⟨f,t⟩ _ z
    exact ⟨(),Walk.contains (susp x) (path (1-i) (Nat.sub_le _ _)) f t
      ((fits_iff _).mpr ((covers i).resolve_left fun e => z (.inr e)))⟩
  separate _ _ _ _ _ _ e := congrArg (Sigma.mk ())
    (Walk.mono (susp x) (path (1-i) (Nat.sub_le _ _)) e)

theorem square (k : SegalFibrant B₀.wreathSystem T) (x : C.Obj) (h : i ≤ 1) :
    Can T (rim (susp x) (side 1 i)) (full _) := by
  have g : Exact T (rim (susp x) (side 1 i)) (partialSquare x i) :=
    (innerTile x h).exact (fun _ => Square.pieces_exact k (by simp [susp]))
  apply (from_exact g).trans _ (rim_has _ _)
  obtain ⟨e,u,_,v⟩ := Square.outer_filling k (Walk.padded (susp x) (path (1-i) (Nat.sub_le _ _))) rfl
  exact (outerTile x h).conditional
    (fun _ z => Outer.Invertible (ground T) (z.val e (.inl u)))
    (fun _ => of_evaluate v) (fun _ _ l => l _ (((outerTile x h).boundary () e).mpr (.inl u)) u)

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
