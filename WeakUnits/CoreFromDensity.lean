module
public import WeakUnits.InertCoreCriterion
public import WeakUnits.GlobeDensity
public import WeakUnits.PureReplacement

@[expose] public section

/-! # Segal locality on the full and pure theta sites via the derived unit of the globe restriction -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {x : C.Obj} {n : Nat}
open PureSite
variable {P Q : Space (arrows n)} {Y : Pre (siteCat n)} {X : Pre (theta n)}

theorem full_core_iff (k : InjectiveFibrant X) :
    SegalFibrant (Support.thetaSystem n) X ↔ Segal (restrict (site n) X) :=
  (levels n).full_iff X k

theorem pure_core_iff (k : InjectiveFibrant Y) :
    SegalFibrant (PureSite.system n) Y ↔ PureSegal (Augmented.forget Y) :=
  (levels n).segal_iff (region n) (Rect.pure_globe n) (closed n) Y (hereditary n) k

theorem transfer_pure (f : Mor P Q) (k : ∀ x, KanObject (P.obj x))
    (l : ∀ x, KanObject (Q.obj x)) (w : f.Weak) :
    PureSegal P ↔ PureSegal Q := by
  let I := (levels n).includeInert (region n)
  let F := (levels n).incidenceOn (region n) (Rect.pure_globe n)
  let a := f.pull I
  have t : a.Weak := fun x => w (I.obj x)
  exact ⟨transfer_unit F a (fun x => k (I.obj x)) (fun x => l (I.obj x)) t,
    Ran.unit_weak (F := F) a (fun x => k (I.obj x)) (fun x => l (I.obj x)) t⟩

theorem pure_model (k : ∀ x, KanObject (P.obj x)) (s : PureSegal P) :
    SegalFibrant (PureSite.system n) (Augmented.presheaf (Ran.replace P)) :=
  (pure_core_iff (Augmented.extend_fibrant (Ran.replaced k))).mpr
    ((transfer_pure (Ran.eta P) k (Probes.object_kan (Ran.replaced k))
      (Ran.unit_id P)).mp s)

theorem pure_binary (k : ∀ x, KanObject (P.obj x)) (s : PureSegal P) (i : Fin n) :
    TrivialFibration (restrictMap (Augmented.presheaf (Ran.replace P))
      (top (PureSite.union (Binary.pos i)))) :=
  Binary.core_extension i (pure_model k s)

end Globes
end
end WeakUnits.Theta.Positive
