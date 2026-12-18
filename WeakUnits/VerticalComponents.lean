module
public import WeakUnits.AnchorLifting
public import WeakUnits.VerticalProducts
public import WeakUnits.ComponentRestriction

@[expose] public section

/-! # Vertical trivial inclusions meet all connected components -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace ComponentsOf

theorem discrete_rel {D : Type} {p : Map (discrete D) Y} {a b : (discrete D).obj 0}
    (h : Arc.Rel p a b) : a = b := by
  induction h with
  | step e =>
    obtain ⟨u,rfl,rfl,_⟩ := e
    rfl
  | rev _ h => exact h.symm
  | concat _ _ h k => exact h.trans k

theorem discrete_unique {D : Type} (a b : Map X (discrete D)) {S : Sub X}
    (v : Vertical.Anodyne S.asPart) (h : ∀ {n} (x : X.obj n), S.has x → a.app x = b.app x) :
    a = b := by
  let p : Map (discrete D) (discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
  have k : KanFibration p := by
    intro K U V i w f g e
    obtain ⟨r,l⟩ := discrete_kan D i w f
    exact ⟨r,l,PartialMap.ext fun _ _ => rfl⟩
  have z (x : X.obj 0) := discrete_rel (Arc.same_lift k a b
    (V := full X) (fun _ _ => trivial) (Boxes.total v) h (fun _ _ => rfl) x trivial)
  exact Map.ext fun {n} x => ((a.natural (Arrow.pick 0) x).symm.trans
    ((z _).trans (b.natural (Arrow.pick 0) x)))

theorem vertical_onto {S : Sub X} (v : Vertical.Anodyne S.asPart) (x : X.obj n) :
    ∃ y : X.obj n, S.has y ∧ X.quotient.app y = X.quotient.app x := by
  let a : Map X (discrete Prop) := ⟨fun _ => True,fun _ _ => rfl⟩
  let b : Map X (discrete Prop) :=
    ⟨fun t => ∃ y : X.obj 0, S.has y ∧ X.quotient.app y = X.quotient.app t,fun u t =>
      congrArg (fun z => ∃ y : X.obj 0, S.has y ∧ X.quotient.app y = z) (X.quotient.natural u t)⟩
  have d : a = b := discrete_unique a b v fun t ht =>
    propext ⟨fun _ => ⟨_, S.stable (Arrow.pick 0) ht,X.quotient.natural _ t⟩,fun _ => trivial⟩
  have h : b.app x := (show (a.app x : Prop) = b.app x from congrArg (fun f => f.app x) d).mp trivial
  obtain ⟨y,e,r⟩ := h
  exact ⟨_,S.stable (Arrow.drop n) e,(X.quotient.natural (Arrow.drop n) y).trans r⟩

theorem detect {S : Sub X} (v : Vertical.Anodyne S.asPart) {T : Sub Y}
    (k : Closed T) (p : Map X Y) (h : ∀ {n} (x : X.obj n), S.has x → T.has (p.app x)) :
    ∀ {n} (x : X.obj n), T.has (p.app x) := by
  intro n x
  obtain ⟨y,e,r⟩ := vertical_onto v x
  exact k ((p.quotient_natural _).trans ((congrArg p.components r).trans
    (p.quotient_natural _).symm)) (h y e)

end ComponentsOf
end WeakUnits.Pasting
