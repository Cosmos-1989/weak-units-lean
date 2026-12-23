module
public import WeakUnits.SplitRows

@[expose] public section

/-! # Unique projection of every row to the two sides of a global seam -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


variable {G : U.Ends → Type} {X : (theta 1).Obj}

variable {s t z x₁ x₂ : Strip G X} {r v : Tile G}

theorem complete_split (D : Widths U) (h : 0 < Shape.len X)
    (p : H r v (portion z h (Nat.le_refl _))) :
    ∃ x y, H x y z ∧ portion x h (Nat.le_refl _) = r ∧ portion y h (Nat.le_refl _) = v := by
  obtain ⟨l,k⟩ : ∃ l, Shape.len X = l+1 := ⟨Shape.len X - 1,by omega⟩
  have w : l < Shape.len X := by omega
  have k' : portion z (Nat.zero_lt_succ l) w = portion z h (Nat.le_refl _) := by
    have e (u) (b : 0 < u) (c : u ≤ Shape.len X) (q : Shape.len X = u) :
        portion z b c = portion z h (Nat.le_refl _) := by subst u; rfl
    exact e _ _ _ k
  obtain ⟨R⟩ := Rows.project D z l w (k'.symm ▸ p)
  obtain ⟨x,ex⟩ := build (N := last G) (X := X) h (fun j => R.fst j.val)
    (fun j b => R.left j (by omega))
  obtain ⟨y,ey⟩ := build (N := last G) (X := X) h (fun j => R.snd j.val)
    (fun j b => R.right j (by omega))
  have m : H x y z := rowwise h (fun j => by
    rw [ex,ey]
    exact R.parts j (by omega)) (by decide)
  have e : (portion x h (Nat.le_refl _)).src = r.src :=
    (congrArg Piece.src (ex ⟨0,h⟩)).trans R.start
  exact ⟨x,y,m,Seam.rigid D _ (portion_h m h _) p (congrArg D.len e)⟩

def width (D : Widths U) (h : 0 < Shape.len X) (x : Strip G X) :=
  D.len (boxes x ⟨0,h⟩).src

theorem rigid (D : Widths U) (h : 0 < Shape.len X) (p : H s t z) (q : H x₁ x₂ z)
    (e : width D h s = width D h x₁) : s = x₁ ∧ t = x₂ := by
  have eq (j : Nat) (l : j < Shape.len X) :
      boxes s ⟨j,l⟩ = boxes x₁ ⟨j,l⟩ ∧ boxes t ⟨j,l⟩ = boxes x₂ ⟨j,l⟩ := by
    induction j with
    | zero => exact Seam.rigid D _ (multiply p ⟨0,h⟩) (multiply q ⟨0,h⟩) e
    | succ j ih =>
      have a := (ih (Nat.lt_of_succ_lt l)).1
      exact Seam.rigid D _ (multiply p ⟨j+1,l⟩) (multiply q ⟨j+1,l⟩)
        (congrArg (fun y : Tile G => D.len y.tgt) a)
  exact ⟨ext h (fun j => (eq j j.isLt).1),ext h (fun j => (eq j j.isLt).2)⟩

theorem width_add (D : Widths U) (h : 0 < Shape.len X) (p : H s t z) :
    width D h z = width D h s + width D h t :=
  D.add (Product.horizontal (multiply (i := 0) p ⟨0,h⟩)).1

end Band

end
end WeakUnits.Cells.Plane
