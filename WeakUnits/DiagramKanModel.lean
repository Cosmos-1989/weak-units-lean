module
public import WeakUnits.SmallKanReplacement
public import WeakUnits.RowFactorization
public import WeakUnits.PresentedRetracts

@[expose] public section

/-! # Applying the functorial Kan replacement separately at every index -/

namespace WeakUnits.Theta.Positive
open Site SmallObject Entire
open Pasting (HEquiv KanTest WeakMap)
noncomputable section
variable {C : Cat} {X Y Z T : Pre C}
namespace ObjectKan

def obj (X : Pre C) : Pre C where
  obj x := Pasting.Shape.obj (X.obj x)
  act f := Pasting.Shape.map (X.act f)
  ident {x _} t := by
    have e : X.act (C.unit x) = Pasting.identity _ := Pasting.Map.ext X.ident
    rw [e,Pasting.Shape.map_id]
    rfl
  comp f g t := by
    have e : (X.act g).thenMap (X.act f) = X.act (C.mul f g) :=
      Pasting.Map.ext (X.comp f g)
    rw [← e,Pasting.Shape.map_comp]
    rfl

def map (a : Transform X Y) : Transform (obj X) (obj Y) where
  val x := Pasting.Shape.map (a.val x)
  natural {x y n} f t := by
    have e : (X.act f).thenMap (a.val x) = (a.val y).thenMap (Y.act f) :=
      Pasting.Map.ext (a.natural f)
    exact congrArg (fun k => @Pasting.Map.app _ _ k n t)
      (((Pasting.Shape.map_comp _ _).symm.trans (congrArg Pasting.Shape.map e)).trans (Pasting.Shape.map_comp _ _))

def unit (X : Pre C) : Transform X (obj X) where
  val x := Pasting.Shape.unit (X.obj x)
  natural {_ _ n} f t := congrArg (fun k => @Pasting.Map.app _ _ k n t)
    (Pasting.Shape.natural (X.act f)).symm

theorem natural (a : Transform X Y) :
    (unit X).thenMap (map a) = a.thenMap (unit Y) :=
  Transform.ext fun x n t =>
    congrArg (fun k => @Pasting.Map.app _ _ k n t) (Pasting.Shape.natural (a.val x))

theorem universal (X : Pre C) (k : InjectiveFibrant T) :
    HEquiv ((unit X).into T) :=
  ((HEquiv.of_iso (unrestricted (obj X) T)).comp (HEquiv.of_trivial
    (Fibrant.strong (injective k) (asMor (unit X)) (fun _ => Pasting.Shape.mono _)
      (fun _ => KanTest.vertical (Pasting.Shape.tested _) (Pasting.Shape.mono _))))).comp
    (HEquiv.of_iso (unrestricted X T).symm)

theorem detect (a : Transform X Y) :
    Theory.Pointwise (map a) ↔ ∀ i, WeakMap (a.val i) :=
  ⟨fun k i => (Pasting.weakMap_iff _).mpr ((Pasting.Shape.criterion _).mp (k i)),
    fun k i => (Pasting.Shape.criterion _).mpr ((Pasting.weakMap_iff _).mp (k i))⟩

end ObjectKan
end
end WeakUnits.Theta.Positive
