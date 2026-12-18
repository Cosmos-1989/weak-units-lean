module
public import WeakUnits.ConstantLatching
public import WeakUnits.DiscreteTarget
public import WeakUnits.CompletedEquivalence

@[expose] public section

/-! # A diagonal lemma for homotopically constant bisimplicial sets -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

namespace Constant
open Skeleta (sk Onto)
open Track (line mono frame along cylinder)
open Cylinder (const)
noncomputable section

open Positive
open DiscreteTarget (point bare)

theorem point_injective {T : Pre base} (k : KanObject (T.obj ())) : InjectiveFibrant T := by
  intro A B i m v f
  obtain ⟨u⟩ := TrivialFibration.contracts (Functions.trivial k (m ()) (v ()))
  let g := bare (u.sectionMap.app (point (f.val ())))
  refine ⟨⟨fun _ => g,?_⟩,?_⟩
  · intro x y n a t
    exact (congrArg g.app (B.ident t)).trans (T.ident _).symm
  have w : (i.val ()).thenMap g = f.val () := congrArg bare (u.right (point (f.val ())))
  exact Transform.ext fun _ _ t => congrArg (fun q => Map.app q t) w

def single (X : Pre delta) : Entire.Double base where
  row _ n := row X n
  vert u := ⟨fun t => (X.obj _).act u t,fun f t => ((X.act f).natural u t).symm⟩
  hor _ := identity _
  vid t := (X.obj _).ident t
  hid _ := rfl
  vcomp u v t := (X.obj _).comp u v t
  hcomp _ _ _ := rfl
  commute _ _ _ := rfl

def embed (X : Pre delta) : Map (X.obj 0) (diag X) := (single X).includeZero.val ()

theorem comparison (h : ∀ m, TrivialFibration (initial X m))
    (k : KanObject (X.obj 0)) (l : KanObject (diag X)) : HEquiv (embed X) := by
  let A := (single X).layer 0
  let B := (single X).diagonal
  let f : Transform A B := (single X).includeZero
  have w {T : Pre base} (t : KanObject (T.obj ())) : HEquiv (f.into T) :=
    (single X).include_equiv (point_injective t)
      (fun i => Entire.into_equiv (fun _ => inclusion h (Nat.zero_lt_succ i)) (point_injective t))
  obtain ⟨s,e⟩ := (w (T := A) k).onto (Transform.id A).plain
  rw [← Transform.plain_forget s] at e
  have d : (B.maps B).cls ((Transform.forget s).thenMap f).plain =
      (B.maps B).cls (Transform.id B).plain :=
    (w (T := B) l).one (congrArg (f.out A).components e)
  exact ⟨(Transform.forget s).val (),
    Realization.at_shape (n := 0) (a := f.thenMap (Transform.forget s)) (b := Transform.id A) e (),
    Realization.at_shape (n := 0) (a := (Transform.forget s).thenMap f) (b := Transform.id B) d ()⟩

end
end Constant

end Bisimplex
end WeakUnits.Theta
