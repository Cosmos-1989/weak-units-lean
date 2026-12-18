module
public import WeakUnits.EnrichedYoneda
public import WeakUnits.TerminalSlide

@[expose] public section

/-! # A small family of monomorphisms detecting objectwise Kan presheaves -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

open Pasting.Cylinder (const meet meet_zero meet_one)
open Pasting.Track (maximum max_zero max_one)
open Pasting.PathObject (ev path)
namespace Endpoints

def atTime (X : Pre C) (i : Fin 2) : Transform X (X.tensor (simplex 1)) :=
  ⟨fun _ => ⟨fun t => (t,const i _),fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem mono (X : Pre C) (i : Fin 2) : Mono (atTime X i) :=
  fun _ _ _ _ e => congrArg Prod.fst e

theorem equivalence (X : Pre C) (i : Fin 2) (x : C.Obj) :
    HEquiv ((atTime X i).val x) := by
  let p : Map ((X.tensor (simplex 1)).obj x) (X.obj x) := ⟨Prod.fst,fun _ _ => rfl⟩
  refine ⟨p,.refl _,?_⟩
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl|rfl
  · exact .step ⟨fun t u => (t.1,meet t.2 u),fun _ _ _ => rfl,
      fun t => Prod.ext rfl (meet_zero _),fun t => Prod.ext rfl (meet_one _)⟩
  exact .symm (.step ⟨fun t u => (t.1,maximum t.2 u),fun _ _ _ => rfl,
      fun t => Prod.ext rfl (max_zero _),fun t => Prod.ext rfl (max_one _)⟩)

def test (x : C.Obj) (i : Fin 2) (n) := Frame.generator (atTime (represented x) i) n

theorem valid (k : InjectiveFibrant T) (x : C.Obj) (i : Fin 2) (n) :
    TrivialFibration ((test x i n).inc.into T) :=
  Frame.valid _ (mono _ _) k
    ((Pasting.KanFibration.trivial_iff (kan (mono _ _) k)).mpr
      (into_equiv (equivalence _ _) k)) n

theorem equation (x : C.Obj) (i : Fin 2) (T : Pre C) :
    ((atShape x (simplex 1) T).inv.thenMap ((atTime (represented x) i).into T)).thenMap
      (evaluate x T) = ev (T.obj x) i :=
  Pasting.Map.ext fun _ => T.ident _

theorem criterion (x : C.Obj) (h : ∀ i n, Extends (test x i n).inc T) : KanObject (T.obj x) := by
  apply Pasting.PathObject.of_lifts
  intro i
  rw [← equation]
  exact Pasting.TrivialFibration.seq
    (Pasting.TrivialFibration.seq (atShape x (simplex 1) T).symm.trivial
      (Frame.criterion _ (mono _ _) (h i))) (yoneda x T).trivial

end Endpoints

end
end Entire
end Positive
end WeakUnits.Theta
