module
public import WeakUnits.PinnedSpine

@[expose] public section

/-! # The union of the initial edge and the face omitting its second vertex -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}

def Miss (u : Delta n m) (j : Nat) := ∀ i, (u.app i).val ≠ j

def fork (m : Nat) : Part (row (m+1)) where
  has u := Inside 0 u ∨ Miss u 1
  stable a _ _ h := h.imp (fun e j => e (a.1.app j)) (fun e j => e (a.1.app j))

def forkEdge (m : Nat) : Hom (row 1) (fork m).obj where
  app x := ⟨x.comp (Repeat.cross 0),.inl fun j => by
    simp only [Delta.comp,Repeat.cross]; omega⟩
  nat _ _ _ := rfl

def branch (m : Nat) : Hom (row m) (fork m).obj where
  app x := ⟨x.comp (low 0),.inr fun j => by
    have h₀ : (0 : Fin (m+1)).val = 0 := rfl
    simp only [Delta.comp,low,Rows.skip]
    split <;> omega⟩
  nat _ _ _ := rfl

theorem returns {u : Delta n (m+1)} (h : Miss u 1) :
    (u.comp (dup 0)).comp (low 0) = u := by
  apply Delta.ext
  intro j
  have t := h j
  apply Fin.ext
  have h₀ : (0 : Fin (m+1)).val = 0 := rfl
  simp only [Delta.comp,dup,low,Rows.skip]
  (repeat' split) <;> omega

def shrink (m : Nat) (Z : Space.{1} 1) :=
  ((incl (maps (forkEdge m) Z)).comp (restrict (branch m) Z)).comp (double m Z)

theorem recovers (m : Nat) (Z : Space.{1} 1) :
    (shrink m Z).comp (forget (forkEdge m) (incl (fork m)) Z) = Hom.id _ := by
  apply Hom.ext
  intro p k x
  apply Subtype.ext
  apply Hom.ext
  intro q l y
  change x.val.app (⟨(y.1.val.comp (dup 0)).comp (low 0),_⟩,y.2) = x.val.app (y.1,y.2)
  rcases y.1.property with t|t
  · obtain ⟨u,r⟩ := through 0 t
    have e : (restrict (rowMap stop) Z).app ((restrict (forkEdge m) Z).app x.val) =
        (restrict (forkEdge m) Z).app x.val := x.property
    have c : (y.1.val.comp (dup 0)).comp (low 0) = (u.comp stop).comp (Repeat.cross 0) := by
      rw [← r]
      change (u.comp ((Repeat.cross 0).comp (dup 0))).comp _ = _
      rw [dup_cross]
      rfl
    refine Eq.trans ?_
      ((app_eq e (p := q) (k := l) (u,y.2)).trans
        (congrArg x.val.app (Prod.ext (Subtype.ext r) rfl)))
    exact congrArg x.val.app (Prod.ext (Subtype.ext c) rfl)
  exact congrArg x.val.app (Prod.ext (Subtype.ext (returns t)) rfl)

end Pin

end MG

end
end WeakUnits.Rezk.Kan
