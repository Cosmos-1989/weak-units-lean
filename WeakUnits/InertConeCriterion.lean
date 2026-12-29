module
public import WeakUnits.GlobeReadingSquare

@[expose] public section

/-! # The strict Segal test on a subsite is precisely the derived cone test on its globes -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {x : C.Obj} {n : Nat}
open Augmented
namespace Faces
variable (R : Faces W) (U : Subsite W) (l : ∀ x, R.system.globe x → U.mem x)
    (r : Closed R.system U) (Y : Pre (allowed U)) (z : Augmented.Shape U)

theorem cone_iff (d : Hereditary W) (k : InjectiveFibrant Y) :
    HEquiv (innerMap r R.origin l z Y) ↔
    HEquiv ((R.cone (Subsite.extend (Augmented.forget Y))).val z.val) :=
  (R.read_iff U l r Y z).trans
    (Faces.iff_cone (R.values_fibrant d (Subsite.extend_fibrant (forget_fibrant k))))

theorem core_iff (k : InjectiveFibrant Y) :
    HEquiv (innerMap r R.origin l z Y) ↔
    TrivialFibration (restrictMap Y (top ((Augmented.system r).core (coord U z)))) := by
  have a := HEquiv.of_iso (represent (coord U z) Y)
  have b := HEquiv.of_iso (pureCore r R.origin l z Y)
  refine ⟨fun h => ?_,fun h => (a.comp (HEquiv.of_trivial h)).comp b⟩
  exact KanFibration.of_equivalence
    (fun i w => (Mapping.lifts _ _ i).mpr (Cross.lift k _ i w))
    (HEquiv.cancel_left a (HEquiv.cancel_right b h))

theorem segal_iff (d : Hereditary W) (k : InjectiveFibrant Y) :
    SegalFibrant (Augmented.system r) Y ↔ R.segalOn U l (Augmented.forget Y) := by
  constructor
  · intro w
    apply Faces.from_all
    intro x p
    exact (R.cone_iff U l r Y ⟨x,p⟩ d k).mp
      ((R.core_iff U l r Y ⟨x,p⟩ k).mpr (w.core _))
  intro s
  refine ⟨k,?_⟩
  rintro (_|z)
  · have a : (Augmented.system r).core none = full (yo (C := allowed U) none) :=
      Part.ext fun {b} f => ⟨fun _ => trivial,fun _ =>
        (Augmented.system r).subglobe ((Augmented.system r).spec (x := b) (z := none) f).2.1
          (show (Augmented.system r).globe none from trivial)⟩
    apply (exact_mapping _).mp
    rw [a]
    exact Exact.refl _ _
  exact (R.core_iff U l r Y z k).mp
    ((R.cone_iff U l r Y z d k).mpr (Faces.to_all s z.val z.property))

end Faces
end Globes
end
end WeakUnits.Theta.Positive
