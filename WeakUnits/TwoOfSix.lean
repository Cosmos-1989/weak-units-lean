module
public import WeakUnits.ArrowAssociator
public import WeakUnits.EquivalenceComponents

@[expose] public section

/-! # Two out of six for arrows of relative Segal diagrams -/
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

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

variable {f g h i j l r : (arr X).obj 0}

theorem triangle_dom (p : Tri X f g i) : (dom X).app i = (dom X).app f := by
  obtain ⟨u,rfl,_,rfl⟩ := p
  exact dom_out u

theorem triangle_cod (p : Tri X f g i) : (cod X).app i = (cod X).app g := by
  obtain ⟨u,_,rfl,rfl⟩ := p
  exact cod_out u

theorem sides (d : A.Good S.wreathSystem)
    (a : Cancels A l g) (b : Cancels A g r) : Same A l r := by
  obtain ⟨u,p,m⟩ := a
  obtain ⟨v,q,n⟩ := b
  obtain ⟨x,y,z,t,w,h,k⟩ := tetra d (composable p) (composable q)
  have f : Binary A := d.spinal _
  have l₁ := (f.compose t p (.refl _) (.refl _)).trans m
  have r₁ := (f.compose w q (.refl _) (.refl _)).trans n
  have left := f.right k (r₁.trans (Rel.of_eq (congrArg (one X).app (composable p).symm)))
  have a : (dom X).app l = (dom X).app r :=
    (cod_one _).symm.trans (((same_ends l₁).2.symm.trans (triangle_cod t)).trans (composable q))
  exact left.symm.trans (f.left h (l₁.trans (Rel.of_eq (congrArg (one X).app a))))

theorem two_of_six (d : A.Good S.wreathSystem) (p : Tri X f g i) (q : Tri X g h j)
    (a : Invertible A i) (b : Invertible A j) : Invertible A g := by
  obtain ⟨s,c⟩ := a
  obtain ⟨t,o⟩ := b
  have k : Binary A := d.spinal _
  obtain ⟨l,u⟩ := k.exists_tri (c.backward.trans (triangle_dom p))
  obtain ⟨r,v⟩ := k.exists_tri ((triangle_cod q).symm.trans o.forward)
  obtain ⟨x,w⟩ := k.exists_tri ((triangle_cod u).trans (composable p))
  obtain ⟨y,z⟩ := k.exists_tri ((composable q).trans (triangle_dom v).symm)
  obtain ⟨m,n,b⟩ := c.right
  obtain ⟨a,e,j⟩ := o.left
  have left : Cancels A l g :=
    ⟨x,w,(assoc d u p w n).trans (b.trans (Rel.of_eq (congrArg (one X).app (triangle_dom u).symm)))⟩
  have right : Same A y ((one X).app ((dom X).app g)) :=
    (assoc d q v e z).symm.trans (j.trans (Rel.of_eq (congrArg (one X).app (triangle_dom q))))
  have h := sides d left (show Cancels A g r from ⟨y,z,right⟩)
  have f : (cod X).app g = (dom X).app l := (composable z).trans (same_ends h).1.symm
  obtain ⟨b,g'⟩ := k.exists_tri f
  exact ⟨l,f,composable w,⟨b,g',(k.compose g' z (.refl _) h).trans right⟩,left⟩
end Action
end
end Outer

end Positive
end WeakUnits.Theta
