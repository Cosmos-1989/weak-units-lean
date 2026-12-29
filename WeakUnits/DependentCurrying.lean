module
public import WeakUnits.DependentOperations

@[expose] public section

/-! # The section correspondence on every subobject of a parameter -/
namespace WeakUnits.Pasting.Frobenius
open Theta (times)
open Cylinder (const)
open PathObject Horn
open Fillers (inc)
noncomputable section
variable {A B C T E X Y Z : Simp} {U R : Sub T} {n m k : Nat}
variable {p : Map E B} {b : Map T B}

def over (b : Map T B) (p : Map E B) (U : Sub T) : Sub (Fork.obj b p) where
  has z := U.has z.fst
  stable f _ := U.stable f

def curry (a : PartialMap (over b p U) X) : PartialMap U (dep p X) where
  val z h :=
    { base := b.app z
      val f x e := a.val ⟨T.act f z,x,(b.natural f z).trans e⟩ (U.stable f h)
      natural f j x l k := by
        refine Eq.trans ?_ (a.natural f ⟨T.act j z,x,(b.natural j z).trans k⟩ (U.stable j h))
        exact a.val_eq _ _ (Fork.Pair.ext (T.comp f j z).symm rfl) }
  natural f z _ := Operation.ext (b.natural f z) fun j _ _ _ =>
    a.val_eq _ _ (Fork.Pair.ext (T.comp j f z) rfl)

def uncurry (b : Map T B) (a : PartialMap U (dep p X))
    (l : a.post (proj p X) = b.partial.restr (inc U)) : PartialMap (over b p U) X where
  val z h := (a.val z.fst h).here z.snd ((val_eq l _ h).trans z.meet)
  natural f z h := by
    have k := ((Fork.obj b p).act f z).meet
    refine Eq.trans (Operation.value_eq (a.natural f z.fst h) (E.act f z.snd) _
      ((congrArg (B.act f) (val_eq l _ h)).trans ?_)) ?_
    · exact (b.natural f _).symm.trans k
    exact (a.val z.fst h).at_face f _ _ ((val_eq l _ h).trans z.meet)

theorem uncurry_curry (a : PartialMap (over b p U) X) :
    uncurry b (curry a) rfl = a :=
  PartialMap.ext fun z _ => a.val_eq _ _ (Fork.Pair.ext (T.ident z.fst) rfl)

theorem curry_uncurry (a : PartialMap U (dep p X)) (l : a.post (proj p X) = b.partial.restr (inc U)) :
    curry (uncurry b a l) = a := by
  apply PartialMap.ext
  intro n z h
  refine Operation.ext (val_eq l z h).symm ?_
  intro m f x r k
  exact Operation.value_eq (a.natural f z h) x
    ((congrArg Operation.base (a.natural f z h)).trans k) k

end
end WeakUnits.Pasting.Frobenius
