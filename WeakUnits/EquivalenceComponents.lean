module
public import WeakUnits.InvertibleArrows
public import WeakUnits.CompleteDegeneracy

@[expose] public section

/-! # The components met by degeneracies consist of invertible arrows -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

variable {f g h j r s : (arr X).obj 0} {a b c : (ob X).obj 0}

def swap (A : Boundary (restrict W.step X) Z) : Map A.ends A.ends where
  app t := ⟨t.key,t.right,t.left,t.atRight,t.atLeft⟩
  natural _ _ := rfl

theorem Invertible.transport (k : Binary A) (l : KanFibration (edgeBase A))
    (u : (arr X).obj 1) (i j : Fin 2) (e : Invertible A (atEnd u i)) :
    Invertible A (atEnd u j) := by
  obtain ⟨g,m⟩ := e
  have b : (edgeBase A).app g = atEnd ((swap A).app ((edgeBase A).app u)) i :=
    (Boundary.Pair.ext (b := (swap A).app ((edgeBase A).app (atEnd u i))) m.forward.symm m.backward).trans
      (Pasting.Arc.natural ((edgeBase A).thenMap (swap A)) _ _)
  obtain ⟨v,rfl,s⟩ := Pasting.Arc.lift l _ _ g b
  have t : (cod X).app u = (dom X).app v := (congrArg Boundary.Pair.left s).symm
  have w : (cod X).app v = (dom X).app u := congrArg Boundary.Pair.right s
  exact ⟨_,together t j,together w j,transport_cancel k l t w m.left j,
    transport_cancel k l w t m.right j⟩

theorem Invertible.components (k : Binary A) (l : KanFibration (edgeBase A))
    (e : (arr X).cls f = (arr X).cls g) :
    Invertible A f ↔ Invertible A g := by
  have p : Components.Path (arr X).edges f g := Quotient.exact e
  clear e
  induction p with
  | step z =>
    obtain ⟨u,rfl,rfl⟩ := z
    exact ⟨transport k l u 0 1,transport k l u 1 0⟩
  | rev _ ih => exact ih.symm
  | concat _ _ ih jh => exact ih.trans jh

theorem Invertible.of_saturated (k : Binary A) (l : KanFibration (edgeBase A))
    (d : (one X).saturation.has f) : Invertible A f := by
  obtain ⟨c,e⟩ := d
  obtain ⟨v,rfl⟩ := (ob X).quotient_onto 0 c
  have s := ((one X).quotient_natural v).trans e
  rw [(arr X).quotient_zero,(arr X).quotient_zero] at s
  exact (components k l s).mp (invertible_one _ _)

/-- Rezk's completeness condition here uses the subspace of arrows
admitting inverse triangles up to paths in the corresponding hom spaces. -/
structure Complete (A : Boundary (restrict W.step X) Z) : Prop where
  test : Vertical.Anodyne (Pasting.inside (one X).range (one X).saturation)
  contains : ∀ f, Invertible A f → (one X).saturation.has f

theorem Complete.linked (d : Complete A) (k : KanFibration (domBase A))
    (e : Invertible A f) : Linked A ((dom X).app f) ((cod X).app f) := by
  refine Pasting.Arc.same_lift k (dom X) (cod X) (one X).inside_sat d.test ?_
    (fun t _ => same_base A t) f (d.contains f e)
  rintro n _ ⟨v,rfl⟩
  exact (dom_one v).trans (cod_one v).symm

end
end Outer

end Positive
end WeakUnits.Theta
