module
public import Geometry.ChainsOfSites
public import Geometry.GridPresentations

@[expose] public section

/-! # The mixed model structures and their individual diagonal Quillen equivalences -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
variable {C D : Theta.Cat} {V : Wide D} {W : Wide C}
  (I : Index V W) {X Y : Full C} {U Z : Full D}
open Mixed (CSS shape diagonal)
open WeakUnits.Geometry.Multi.Global (unrestricted truncatedGrid)
open Presented (completeTheta topTheta)
variable {j n r : ℕ}

def mixed (n r : ℕ) : Presented (shape n r) where
  models X := CSS n r (read X)
  condition := CSS n r
  theory := Mixed.Presentation.theory n r
  agrees := ⟨fun _ => Iff.rfl,fun h => (fibrant_iff _).mpr h.fibrant⟩

theorem characterization (X : Full (shape n r)) : letI := Recognition.model (mixed n r)
    IsFibrant X ↔ CSS n r (read X) := Recognition.fibrant _ _

theorem step (n r : ℕ) : AtSites (mixed (n+1) r) (mixed n (r+1)) (diagonal n r).toFun :=
  change_of_site _ _ _ (Mixed.comparison n r)

theorem chain {M : Pre D → Prop} {N : Pre C → Prop} {F : Theta.Fun D C}
    (p : Mixed.Route j M N F) {P : Presented C} {Q : Presented D}
    (e : ∀ X, N X ↔ P.condition X) (d : ∀ Y, M Y ↔ Q.condition Y) : AtSites P Q F := by
  induction p with
  | empty _ => exact identity (fun T => (e T).symm.trans (d T))
  | @step j A M n r u _ ih =>
    have g : AtSites (mixed n (r+1)) Q u := ih (fun _ => Iff.rfl) d
    have f : AtSites P (mixed n (r+1)) (diagonal n r).toFun :=
      change e (fun _ => Iff.rfl) (step n r)
    exact fun {_} a => AtSites.comp f g a

theorem full (n : ℕ) : AtSites (completeTheta n) (unrestricted n) (rho n).toFun :=
  chain (Mixed.route n) (fun _ => Iff.rfl) (fun _ => Mixed.last)

theorem top (n : ℕ) : AtSites (topTheta n) (truncatedGrid n) (rho n).toFun :=
  change_of_site _ _ _ (Mixed.rectangular (Theta.Positive.Rect.Multi.truncated n))

end
end WeakUnits.Geometry.Sites.Rectangular
