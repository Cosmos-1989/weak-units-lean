module
public import WeakUnits.HomologyPrism
public import WeakUnits.NerveContraction

@[expose] public section

/-! # Nerve edges, integer cocycles and homology of nullhomotopic maps -/

namespace WeakUnits.Pasting.Integral
open Theta.Strings (endpoints triangle arrow_ext)
open Cylinder (const)
variable {X Y Z : Simp} {A B : Type}

open Integral.Sum

theorem constant_zero (f : Map X Y) (v : Y.obj 0)
    (h : ∀ e : X.obj 1, f.app e = Y.constant v 1) (u : H₁ X) : push f u = 0 := by
  refine Quotient.inductionOn u ?_
  intro a
  apply equal.mpr
  refine ⟨map (fun _ => Y.constant v 2) a.chain,fun t => ?_⟩
  change eval t (map f.app a.chain) - 0 = _
  simp only [mapped,h,d₁,Y.constant_natural,Int.sub_self,Int.zero_add,Int.sub_zero]

open Ordinary Bar
variable {J K : Category.{0,0}} {x y : J.Obj}

theorem null_zero (f : Map X (nerve K)) (v : K.Obj)
    (h : ∀ e : X.obj 1, f.app e = Bar.String.const v 1) (u : H₁ X) :
    push f u = 0 :=
  constant_zero f (Bar.String.const v 0) h u

theorem contract_zero {f : Fun J K} {v : K.Obj}
    (h : Homotopic (induced f) (induced (fix J v))) (u : H₁ (nerve J)) :
    push (induced f) u = 0 :=
  (invariant h u).trans (null_zero _ v (fun _ => rfl) u)

theorem vanishes (c : Contracts J) (u : H₁ (nerve J)) : u = 0 :=
  (push_id u).symm.trans ((invariant c.eq u).trans (null_zero _ c.point (fun _ => rfl) u))

def edge (f : J.Hom x y) : (nerve J).obj 1 :=
  let s : Change (fix J x) (fix J y) :=
    ⟨fun _ => f,fun _ => (J.left f).trans (J.right f).symm⟩
  s.switch (Bar.String.const x 1) (Arrow.ident 1)

theorem boundary_edge (a : (nerve J).obj 0 → Int) (f : J.Hom x y) :
    d₀ (nerve J) a (edge f) = a (Bar.String.const y 0) - a (Bar.String.const x 0) := rfl

def nerveCocycle (J : Category.{0,0}) (w : J.Obj → J.Obj → Int)
    (h : ∀ {x y z}, J.Hom x y → J.Hom y z → w x z = w x y + w y z) :
    Cocycle (nerve J) where
  value e := w (e.obj 0 (by decide)) (e.obj 1 (by decide))
  closed t := by
    let f := t.hom 0 1 (by decide) (by decide)
    let g := t.hom 1 2 (by decide) (by decide)
    change w (t.obj 1 _) (t.obj 2 _) - w (t.obj 0 _) (t.obj 2 _) +
      w (t.obj 0 _) (t.obj 1 _) = 0
    rw [h f g]
    omega

end WeakUnits.Pasting.Integral
