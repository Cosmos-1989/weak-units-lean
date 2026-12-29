module
public import WeakUnits.MixedRestriction

@[expose] public section

/-! # A single diagonal detects equivalences and detects homotopically constant object rows -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}

theorem detect_map {X Y : Pre (shape (n+1) r)}
    (h : CSS (n+1) r X) (k : CSS (n+1) r Y) (p : Transform X Y)
    (w : ∀ t, HEquiv (p.val ((diagonal n r).obj t))) : ∀ t, HEquiv (p.val t) := by
  induction r with
  | zero =>
    apply (Rect.detect (n := n+1) (Outer.CompleteSegal.fibrant h)
      (Outer.CompleteSegal.fibrant k) p).mp
    rintro ⟨i,t⟩
    exact w (i,(rho n).obj t)
  | succ r ih =>
    rintro ⟨i,t⟩
    exact ih (h.row i) (k.row i) (laneMap p i) (fun s => w (i,s)) t

def ConstantAt (X : Pre C) (x : C.Obj) := HEquiv (X.act (C.last x))

theorem factor {X : Pre (delta C)} (i : Nat) (t : C.Obj) :
    X.act ((delta C).last (i,t)) =
      (X.act ((delta C).last (i,C.pt))).thenMap ((lane X i).act (C.last t)) := by
  let e : (delta C).hom (i,t) (i,C.pt) := (Pasting.Arrow.ident i,C.last t)
  apply Pasting.Map.ext
  intro j z
  exact ((X.comp e ((delta C).last (i,C.pt)) z).trans
    (congrArg (fun g => (X.act (x := (i,t)) (y := (delta C).pt) g).app z)
      ((delta C).unique _))).symm

theorem detect_constant {X : Pre (shape (n+1) r)}
    (k : CSS (n+1) r X) (w : ∀ t, ConstantAt X ((diagonal n r).obj t)) :
    ∀ t, ConstantAt X t := by
  induction r with
  | zero =>
    apply Rect.detect_constant (n := n+1) k
    rintro ⟨i,t⟩
    exact w (i,(rho n).obj t)
  | succ r ih =>
    rintro ⟨i,t⟩
    have v : ConstantAt X (i,(shape (n+1) r).pt) := by
      rw [← terminal n r]
      exact w (i,_)
    refine (congrArg HEquiv (factor (C := shape (n+1) r) (X := X) i t)).mpr
      (HEquiv.comp v (ih (k.row i) ?_ t))
    intro s
    apply HEquiv.cancel_left v
    exact (congrArg HEquiv (factor (C := shape (n+1) r) (X := X) i
      ((diagonal n r).obj s))).mp (w (i,s))

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
