module
public import WeakUnits.PathObject
public import WeakUnits.DiscreteKan

@[expose] public section

/-! # Two endpoint maps detect the vertical Kan condition -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace PathObject
open Track

open Relative Relative.Terminal CutMaps.Nerve
open Theta.Descent (ordinalOp)

def boolean (t : Arrow n 1) := CutMaps.thenMap (ordinalOp t) traverse

theorem inverse (t : Simplex interval n) : boolean (Arrow.time t) = t := by
  apply CutMaps.map_eq
  intro j
  change decide ((if (show Bool from t.app j) = true then 1 else 0 : Nat) = 1) = t.app j
  cases h : (show Bool from t.app j) <;> exact h.symm

theorem ends (e : Bool) :
    boolean (const (if e then 1 else 0) n) = endpoint n e := by cases e <;> rfl

theorem of_lifts (l : ∀ i, TrivialFibration (ev X i)) : KanObject X := by
  apply KanObject.of_test
  intro e Y A f h hf hh he
  let U : Sub Y.asSimp := ⟨A.holds,fun u t d => A.stable (ordinalOp u) t d⟩
  let i : Fin 2 := if e then 1 else 0
  let g : Below U (full Y.asSimp) := fun _ _ => trivial
  let a : PartialMap (line U) X :=
    ⟨fun t d => h t.1 d (boolean t.2),fun u t d => (hh (ordinalOp u) _ d (boolean t.2)).symm⟩
  let b : PartialMap (full Y.asSimp) X := ⟨fun t _ => f t,fun u t _ => (hf (ordinalOp u) t).symm⟩
  have eq : along a i = b.restr g :=
    PartialMap.ext fun t d => (congrArg (h t d) (ends e)).trans (he t d)
  obtain ⟨q,s,t⟩ := (lifts i g).mp (l i g) a b eq
  refine ⟨fun y u => q.val (y,Arrow.time u) trivial,
    fun u y v => (q.natural (Arrow.fromOp u) (y,Arrow.time v) trivial).symm,?_,?_⟩
  · intro n y d v
    exact (val_eq s (y,Arrow.time v) d).trans (congrArg (h y d) (inverse v))
  intro n y
  have u : Arrow.time (endpoint n e) = const i n := by cases e <;> rfl
  exact (congrArg (fun v => q.val (m := n) (y,v) trivial) u).trans (val_eq t y trivial)

theorem test (X : Simp) :
    KanObject X ↔ ∀ (i : Fin 2) n, ExtendAt X i (Skeleta.attachBoundary n) := by
  refine ⟨?_,fun k => of_lifts fun i => Skeleta.trivial_iff.mpr
    (fun n => (lifts i _).mpr (k i n))⟩
  intro k i n a b h
  have j : Below (Skeleta.boundary n) (full _) := Skeleta.attachBoundary n
  have g : a.EqualOn (edge b i) := by
    rintro m ⟨x,t⟩ l ⟨v,w⟩
    change t = const i m at w
    subst t
    exact val_eq h x l
  obtain ⟨r,z⟩ := k (includeEnd j i) (either _ _ _) (a.glue (edge b i) g)
  exact ⟨r,PartialMap.ext fun x l => (val_eq z x (.inl l)).trans (a.first _ g x l),
    PartialMap.ext fun x l => (val_eq z (x,const i _) (.inr ⟨l,rfl⟩)).trans
      (a.second _ g _ ⟨l,rfl⟩)⟩

end PathObject
end WeakUnits.Pasting
