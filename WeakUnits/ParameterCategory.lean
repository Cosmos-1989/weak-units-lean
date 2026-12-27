module
public import WeakUnits.ModelCotensors
public import WeakUnits.PresentedLocalization

@[expose] public section

/-! # Relative categories of presheaf maps depending on a common parameter -/

namespace WeakUnits.Theta.Positive.Parameters
open Site SmallObject Entire
open Pasting (Simp Arrow Map simplex HEquiv TrivialFibration)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {X Y Z T : Pre C} {K L : Simp}
  {m k n : Nat}

open Ordinary (Relative RelFun Change Zigzag)
open Rect.Multi (diagrams)

abbrev Maps (K : Simp) (X Y : Pre C) := Transform (X.tensor K) Y

def const (K : Simp) (f : Transform X Y) : Maps K X Y where
  val x := ⟨fun t => (f.val x).app t.1,fun u t => (f.val x).natural u t.1⟩
  natural g t := f.natural g t.1

def atVertex (v : K.obj 0) (f : Maps K X Y) : Transform X Y where
  val x := {
    app t := (f.val x).app (t,K.constant v _)
    natural u t := by
      refine Eq.trans ?_ ((f.val x).natural u (t,K.constant v _))
      exact congrArg (fun z => (f.val x).app ((X.obj x).act u t,z)) (K.comp u (Arrow.drop _) v).symm }
  natural g t := f.natural g (t,K.constant v _)

def compose (f : Maps K X Y) (g : Maps K Y Z) : Maps K X Z where
  val x := {
    app t := (g.val x).app ((f.val x).app t,t.2)
    natural u t := (congrArg (fun z => (g.val x).app (z,K.act u t.2))
      ((f.val x).natural u t)).trans ((g.val x).natural u ((f.val x).app t,t.2)) }
  natural i t := (congrArg (fun z => (g.val _).app (z,t.2))
    (f.natural i t)).trans (g.natural i ((f.val _).app t,t.2))

def family (M : Pre C → Prop) (K : Simp) : Relative.{1,0} where
  Obj := (diagrams M).Obj
  Hom X Y := Maps K X.val Y.val
  one X := const K (Transform.id X.val)
  mul := compose
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ v x, HEquiv ((atVertex v f).val x)

def enter (M : Pre C → Prop) (K : Simp) : RelFun (diagrams M) (family M K) where
  obj X := X
  map := const K
  one _ := rfl
  mul _ _ := rfl
  weak _ w _ := w

def eval (M : Pre C → Prop) (v : K.obj 0) : RelFun (family M K) (diagrams M) where
  obj X := X
  map := atVertex v
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h v

def reindex (M : Pre C → Prop) (u : Map K L) : RelFun (family M L) (family M K) where
  obj X := X
  map {X Y} f := (X.val.vary u).thenMap f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f h v x := by
    have q : (atVertex v ((X.val.vary u).thenMap f)).val x =
        (atVertex (u.app v) f).val x := by
      apply Pasting.Map.ext
      intro n t
      exact congrArg (fun z => (f.val x).app (t,z)) (u.natural (Arrow.drop n) v)
    exact q.symm ▸ h (u.app v) x

theorem ids (M : Pre C → Prop) (K : Simp) : Rezk.Kan.MG.Ids (family M K) :=
  fun _ _ => Theory.model_ids M _

theorem laws (M : Pre C → Prop) (K : Simp) : Rezk.WeakLaws (family M K) where
  compose h k v x := (h v x).comp (k v x)
  cancel h k v x := HEquiv.cancel_right (h v x) (k v x)

end
end WeakUnits.Theta.Positive.Parameters
