module
public import Geometry.PositiveComponents

@[expose] public section

/-! # Components of the prescribed-boundary spaces in the positive test -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

open Theta.Strings Theta.Collapse.Wreath
open Cells Cells.Native Cells.Native.Recognition
namespace RecognitionTest
variable {B : Type} {n d w : ℕ} {S : Signature B d w}

section
variable {C : Theta.Cat} {W : Wide C} (E : Positive.Space W.step)
    (a b : GlobeTest.Obj E) (x : C.Obj)

abbrev face (j : Bool) := E.act (GlobeTest.ends x j) (GlobeTest.mem W x j)

abbrev boundary := Endpoints.fixed (face E x false) (face E x true) a b

def fix : space ((GlobeTest.space E a b).obj x) ≃ₜ boundary E a b x :=
  Endpoints.compare (face E x false) (face E x true) a b

theorem fix_val (z) :
    (fix E a b x z).val = realize (GlobeTest.slice E a b x).incl z := rfl

theorem boundary_closed : IsClosed (boundary E a b x) :=
  Endpoints.closed (face E x false) (face E x true) a b
end

open PositiveFamily (target mark onHom)
variable {A : Layer S} {h : d < w} {N : System A.next (site n)}
    {E : B → Positive.Space (site (n+1))}
    (q : ∀ a, Mor ((extend h N).space a) (E a)) (b : A.Ends)

abbrev fibre := boundary (E b.wall) (mark q b.src) (mark q b.tgt) (theta n).pt

def fibreChart : space ((target q b).obj (theta n).pt) ≃ₜ fibre q b :=
  fix (E b.wall) (mark q b.src) (mark q b.tgt) (theta n).pt

def inFibre (t : (N.atShape (theta n).pt).X b) : ZerothHomotopy (fibre q b) :=
  .mk (fibreChart q b (vertex _ (PositiveFamily.label (onHom q) b t)))

theorem inFibre_eq (t) :
    inFibre q b t =
      Based.componentIso (fibreChart q b).toHomotopyEquiv (send (onHom q) b t) := rfl

theorem onto_fibre :
    Function.Surjective (inFibre q b) ↔ Function.Surjective (send (onHom q) b) := by
  let e := Based.componentIso (fibreChart q b).toHomotopyEquiv
  change Function.Surjective (e ∘ send (onHom q) b) ↔ _
  constructor
  · intro u z
    obtain ⟨x,h⟩ := u (e z)
    exact ⟨x,e.injective h⟩
  exact fun u => e.surjective.comp u

theorem one_fibre :
    Function.Injective (inFibre q b) ↔ Function.Injective (send (onHom q) b) := by
  let e := Based.componentIso (fibreChart q b).toHomotopyEquiv
  change Function.Injective (e ∘ send (onHom q) b) ↔ _
  constructor
  · intro u x y h
    exact u (congrArg e h)
  exact fun u => e.injective.comp u

end RecognitionTest
end
end WeakUnits.Geometry
