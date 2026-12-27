module
public import WeakUnits.FunctionHomotopy
public import WeakUnits.DiscreteKan

@[expose] public section

/-! # A degreewise monic simplicial homotopy equivalence passes the vertical test -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Functions
variable {f : Map X Y} {u : Below U V}

theorem fillers (h : Lifts (pre f Z) u)
    (a : Map (times X V.toSimp) Z) (b : Map (times Y U.toSimp) Z)
    (e : Boxes.Pair f u.embed a b) :
    ∃ q : Map (times Y V.toSimp) Z,
      (∀ {n} (x : X.obj n) (y : V.toSimp.obj n), q.app (m := n) (f.app x,y) = a.app (x,y)) ∧
      (∀ {n} (x : Y.obj n) (y : U.toSimp.obj n), q.app (m := n) (x,u.embed.app y) = b.app (x,y)) := by
  have matchAt : (encode b).post (pre f Z) = (encode a).restr u := by
    apply PartialMap.ext
    intro n x v
    exact Map.ext fun t => (e t.1 ⟨_,U.stable t.2 v⟩).symm
  obtain ⟨q,l,r⟩ := h _ _ matchAt
  exact ⟨decode q,fun {n} x y => congrArg (fun g : Map (times X V.toSimp) Z =>
    g.app (m := n) (x,y)) ((congrArg decode r).trans (decode_encode a)),
    fun {n} x y => congrArg (fun g : Map (times Y U.toSimp) Z =>
      g.app (m := n) (x,y)) ((congrArg decode l).trans (decode_encode b))⟩

end Functions

/-- Lifts of the maps of function complexes give extensions over the
pushout products defining the vertical test. -/
theorem vertical_of_pre {a : Map X Y}
    (h : ∀ {T}, KanObject T → TrivialFibration (Functions.pre a T)) :
    Theta.VerticalTest a := by
  intro T D W k p
  let V := full D.asSimp
  let U : Sub D.asSimp := ⟨W.holds,fun u x => W.stable (Theta.Descent.ordinalOp u) x⟩
  let u : Below U V := fun _ _ => trivial
  have t : KanObject T.asSimp := KanObject.of_test (X := T.asSimp) k
  let v : Map (times X V.toSimp) T.asSimp :=
    ⟨fun x => p.val (a.app x.1,x.2.val) (.inl ⟨_,rfl⟩),by
      intro m n f x
      have eq {s t : (Vertical.product Y.asSpace D).obj m}
          (h : (Vertical.box a.range.asPart W).holds s) (g : (Vertical.box a.range.asPart W).holds t)
          (e : s = t) : p.val s h = p.val t g := by cases e; rfl
      exact (eq (s := (a.app (X.act f x.1),D.pull (Theta.Descent.ordinalOp f) x.2.val))
        (t := (Vertical.product Y.asSpace D).pull (Theta.Descent.ordinalOp f) (a.app x.1,x.2.val)) _
        (.inl ⟨X.act f x.1,a.natural f x.1⟩) (Prod.ext (a.natural f x.1) rfl)).trans
        (p.nat (Theta.Descent.ordinalOp f) (a.app x.1,x.2.val) (.inl ⟨x.1,rfl⟩)).symm⟩
  let w : Map (times Y U.toSimp) T.asSimp :=
    ⟨fun x => p.val (x.1,x.2.val) (.inr x.2.property),
      fun f x => (p.nat (Theta.Descent.ordinalOp f) (x.1,x.2.val) (.inr x.2.property)).symm⟩
  obtain ⟨q,l,r⟩ := Functions.fillers (h t u) v w (fun _ _ => rfl)
  refine ⟨fun x => q.app (x.1,⟨x.2,trivial⟩),fun f x => (q.natural (Arrow.fromOp f) (x.1,⟨x.2,trivial⟩)).symm,?_⟩
  rintro n ⟨y,z⟩ (⟨x,h⟩|h)
  · change a.app x = y at h
    subst y
    exact l x ⟨z,trivial⟩
  exact r y ⟨z,h⟩

theorem HEquiv.vertical {a : Map X Y} (e : HEquiv a)
    (i : ∀ n, Function.Injective (@a.app n)) : Theta.VerticalTest a :=
  vertical_of_pre (fun {_} t => Functions.weak_inclusion t i e)

end WeakUnits.Pasting
