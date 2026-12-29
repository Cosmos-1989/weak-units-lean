module
public import WeakUnits.CoreFromDensity
public import WeakUnits.ActualPositiveMaps

@[expose] public section

/-! # Binary restriction tested on the nerves over the genuine shapes -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
namespace Concrete
variable {C : Cat} {W : Wide C} {X : SetPre (Augmented.cat W)} {A B : Part X}
    {P Q : Space W} {K L : Simp}

open PureSite
variable {n : Nat} {P : Space (arrows n)}

abbrev shape (i : Fin n) := yo (Binary.pos i)
abbrev domain (i : Fin n) := PureSite.union (Binary.pos i)

theorem no_formal {i : Fin n} (A : Part (Concrete.shape i)) : NoExtra A :=
  fun f _ => nomatch f

theorem parts {i : Fin n} {x : (siteCat n).Obj} (f : (siteCat n).hom x (Binary.pos i)) :
    (domain i).has f ↔ ((PureSite.system n).core (Binary.pos i)).has f ∨ low n x :=
  membership f (Binary.real i)

theorem binary (i : Fin n) (k : Fibrant P) (s : Globes.PureSegal P) :
    TrivialFibration (select (Augmented.presheaf P) (top (domain i))) :=
  let y := (Globes.pure_core_iff (Augmented.extend_fibrant k)).mpr s
  ((exact_mapping _).mpr (Binary.core_extension i y)).select_trivial

theorem derived_binary (i : Fin n) (k : ∀ x, KanObject (P.obj x)) (s : Globes.PureSegal P) :
    TrivialFibration (select (Augmented.presheaf (Ran.replace P)) (top (domain i))) :=
  ((exact_mapping _).mpr (Globes.pure_binary k s i)).select_trivial

end Concrete
end
end WeakUnits.Theta.Positive
