module
public import WeakUnits.FamilyCodes

@[expose] public section

/-! # The universal projection lifts horns, before any base fibrancy assertion -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}

theorem local_test {F : Family X Z}
    (h : ∀ n (a : Map (simplex n) X), Fills (fst (pull F a))) :
    Fills (fst F) := by
  intro n i l k a b e
  have v {m} (x : Arrow m n) (t : (horn n i).has x) :
      (pull F b.global).has (x,(snd F).app (a.val x t)) := by
    have r : (fst F).app (a.val x t) = b.global.app x := val_eq e x t
    exact Eq.mp (congrArg (fun y => F.has (y,(snd F).app (a.val x t))) r)
      (a.val x t).property
  let c : PartialMap (horn n i) (pull F b.global).toSimp :=
    ⟨fun x t => ⟨(x,(snd F).app (a.val x t)),v x t⟩,
      fun u x t => Subtype.ext (Prod.ext rfl (congrArg (snd F).app (a.natural u x t)))⟩
  obtain ⟨q,d,o⟩ := h n b.global n i l k c (identity _).partial rfl
  refine ⟨q.post (project F b.global),PartialMap.ext ?_,PartialMap.ext ?_⟩
  · intro m x t
    exact pair_ext ((congrArg b.global.app (congrArg (fst _).app (val_eq d x t))).trans
      (val_eq e x t).symm) (congrArg (snd (pull F b.global)).app (val_eq d x t))
  intro m x t
  exact congrArg b.global.app (val_eq o x t)

theorem on_simplex (b : Map (simplex n) (codes Z)) :
    pull (universal Z) b = (b.app (Arrow.ident n)).val :=
  Sub.ext fun s => decipher b (Arrow.ident n) s.1 s.2

theorem universal_fills (Z : Simp) : Fills (fst (universal Z)) := by
  apply local_test
  intro n b
  rw [on_simplex]
  exact (b.app (Arrow.ident n)).property

end
end WeakUnits.Pasting.Horn.Classifier
