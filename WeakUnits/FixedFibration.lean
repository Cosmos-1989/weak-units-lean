module
public import WeakUnits.DiscreteKan
public import WeakUnits.StrictRestriction

@[expose] public section

/-! # The homotopy pullback test for the assigned lower-dimensional labelling -/
namespace WeakUnits.Theta
open Site
open Pasting (KanObject KanFibration PartialMap)
variable {C : Cat} {S : Support C} {d : Height S}
    {X Y Z : Pre C} {K : SetPre C} {x : C.Obj}

theorem pullback.fibration (a : Transform X Z) (b : Transform Y Z)
    (f : KanFibration (a.val x)) : KanFibration ((snd a b).val x) := by
  intro P U V i u l r e
  have sq : (l.post ((fst a b).val x)).post (a.val x) =
      (r.post (b.val x)).restr i := by
    apply PartialMap.ext
    intro n t k
    exact (Pair.agree (l.val t k)).trans
      (congrArg (b.val x).app (congrArg (fun p => PartialMap.val p t k) e))
  obtain ⟨p,g,m⟩ := f i u _ _ sq
  let q : PartialMap V ((pullback a b).obj x) :=
    { val := fun t k => ⟨p.val t k,r.val t k,congrArg (fun p => PartialMap.val p t k) m⟩
      natural := fun d t k => Pair.ext (p.natural d t k) (r.natural d t k) }
  exact ⟨q,PartialMap.ext fun t k => Pair.ext (congrArg (fun p => PartialMap.val p t k) g)
    (congrArg (fun p => PartialMap.val p t k) e.symm),rfl⟩

namespace Height
variable (d : Height S)

theorem unit_fibration (f : InjectiveFibrant X) (x) : KanFibration ((d.unit X).val x) :=
  evaluate_fib f (d.sk x)

theorem skeleton_fibration (a : Transform Y X) (f : InjectiveFibrant X) (x) :
    KanFibration ((d.skeleton a).val x) :=
  pullback.fibration _ _ (d.unit_fibration f x)

theorem right_kan (f : InjectiveFibrant X) (x) : KanObject ((d.right X).obj x) :=
  space_kan f (d.sk x)

theorem right_discrete (K : SetPre C) (x) :
    (d.right K.const).obj x = Pasting.discrete (Label (d.sk x) K) := rfl

/-- The homotopy pullback is exhibited by a strict pullback of Kan
objects with the comparison from X a fibration. -/
theorem fibrant_diagram (a : Transform K.const X) (f : InjectiveFibrant X) (x) :
    KanObject (X.obj x) ∧ KanObject ((d.right X).obj x) ∧
      KanObject ((d.right K.const).obj x) ∧ KanFibration ((d.unit X).val x) ∧
      KanFibration ((d.skeleton a).val x) ∧ KanObject ((d.fixed a).obj x) := by
  have k : KanObject ((d.right K.const).obj x) := Pasting.discrete_kan (Label (d.sk x) K)
  exact ⟨object_kan f x,d.right_kan f x,k,d.unit_fibration f x,d.skeleton_fibration a f x,
    KanFibration.domain (d.skeleton_fibration a f x) k⟩

end Height
end WeakUnits.Theta
