module
public import WeakUnits.InjectiveRetracts
public import WeakUnits.InjectiveDescent

@[expose] public section

/-! # Mapping simplicial sets and currying in the parameter

The m-simplices are horizontal maps with a full Δ[m] parameter.
The two currying operations work over subobjects and are strict inverses.
-/
namespace WeakUnits.Theta.Site
open Pasting (Arrow Simp Map PartialMap Sub simplex)
variable {C : Cat} {T : Pre C} {X : SetPre C} {A B : Part X}
    {Y : Simp} {U V : Sub Y} {m n : Nat}

def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) :=
  ⟨fun g => g.comp f,fun _ _ => rfl⟩

def changeParameter (T : Pre C) (f : Arrow m n) :
    NatMap (power T (Pasting.full (simplex n))) (power T (Pasting.full (simplex m))) :=
  ⟨fun t => PartialMap.pull t (simplexMap f) (fun _ _ => trivial),fun _ _ => rfl⟩

def mapping (A : Part X) (T : Pre C) : Simp where
  obj n := Label A (power T (Pasting.full (simplex n)))
  act f t := t.post (changeParameter T f)
  ident _ := rfl
  comp _ _ _ := rfl

def restrictMap (T : Pre C) (h : Below A B) : Map (mapping B T) (mapping A T) :=
  ⟨fun t => Label.restr t h,fun _ _ => rfl⟩

namespace Mapping

def uncurry (p : PartialMap U (mapping A T)) : Label A (power T U) where
  val s k := {
    val t g := PartialMap.val (Label.val (p.val t g) s k) (Arrow.ident _) trivial
    natural := by
      intro m n u t g
      have e := p.natural u t g
      exact (congrArg (fun a : (mapping A T).obj m =>
        PartialMap.val (Label.val a s k) (Arrow.ident _) trivial) e).trans
          (PartialMap.natural (Label.val (p.val t g) s k) u (Arrow.ident _) trivial) }
  natural f s k := PartialMap.ext fun t g =>
    congrArg (fun a => PartialMap.val a (Arrow.ident _) trivial) (Label.natural (p.val t g) f s k)

def curry (p : Label A (power T U)) : PartialMap U (mapping A T) where
  val t k := {
    val s g := {
      val f _ := PartialMap.val (p.val s g) _ (U.stable f k)
      natural u f _ := (PartialMap.val_eq (p.val s g) _ _ (Y.comp u f t).symm).trans
        (PartialMap.natural (p.val s g) u _ (U.stable f k)) }
    natural f s g := PartialMap.ext fun a _ =>
      congrArg (fun z => PartialMap.val z _ (U.stable a k)) (p.natural f s g) }
  natural f t _ := Label.ext fun s g => PartialMap.ext fun a _ =>
    PartialMap.val_eq (p.val s g) _ _ (Y.comp a f t)

theorem uncurry_curry (p : Label A (power T U)) : uncurry (curry p) = p :=
  Label.ext fun s g => PartialMap.ext fun t k =>
    PartialMap.val_eq (p.val s g) (U.stable _ k) k (Y.ident t)

theorem curry_uncurry (p : PartialMap U (mapping A T)) : curry (uncurry p) = p := by
  apply PartialMap.ext
  intro n t k
  apply Label.ext
  intro x s g
  apply PartialMap.ext
  intro m f _
  exact congrArg (fun a : (mapping A T).obj m =>
    PartialMap.val (Label.val a s g) (Arrow.ident _) trivial) (p.natural f t k)

theorem lifts (T : Pre C) (h : Below A B) (u : Pasting.Below U V) :
    Pasting.Lifts (restrictMap T h) u ↔ Lifts (test T u) h := by
  constructor
  · intro f a b e
    obtain ⟨t,k,l⟩ := f (curry b) (curry a) (congrArg curry e.symm)
    exact ⟨uncurry t,(congrArg uncurry l).trans (uncurry_curry a),
      (congrArg uncurry k).trans (uncurry_curry b)⟩
  intro f a b e
  obtain ⟨t,k,l⟩ := f (uncurry b) (uncurry a) (congrArg uncurry e.symm)
  exact ⟨curry t,(congrArg curry l).trans (curry_uncurry a),
    (congrArg curry k).trans (curry_uncurry b)⟩

end Mapping
end WeakUnits.Theta.Site

namespace WeakUnits.Pasting
def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
end WeakUnits.Pasting

namespace WeakUnits.Theta.Site
variable {C : Cat} {T : Pre C} {X : SetPre C} {A B : Part X}

theorem exact_mapping (h : Below A B) :
    Exact T A B ↔ Pasting.TrivialFibration (restrictMap T h) :=
  by
  constructor
  · rintro ⟨_,k⟩ Z U V u
    exact (Mapping.lifts _ _ u).mpr (k u)
  intro k
  exact ⟨h,fun u => (Mapping.lifts _ _ u).mp (k u)⟩

end WeakUnits.Theta.Site
