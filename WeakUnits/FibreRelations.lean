module
public import WeakUnits.AnchorLifting

@[expose] public section

/-! # Component equality in strict fibres and functoriality under maps over the base -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Arc
variable {p : Map X Y} {a b c : X.obj 0} {u v : X.obj 1} {i : Fin 2}

theorem send {q : Map A B} (f : Map X A) (h : Rel p a b)
    (s : ∀ u, Still p u → Still q (f.app u)) : Rel q (f.app a) (f.app b) :=
  h.map f.app (by
    rintro _ _ ⟨u,rfl,rfl,t⟩
    exact ⟨_,(natural f u _).symm,(natural f u _).symm,s u t⟩)

theorem along {q : Map A B} (f : Map X A) (g : Map Y B)
    (w : f.thenMap q = p.thenMap g) (h : Rel p a b) : Rel q (f.app a) (f.app b) := by
  apply send f h
  rintro u ⟨z,e⟩
  refine ⟨g.app z,?_⟩
  exact (congrArg (fun t : Map X B => t.app u) w).trans
    ((congrArg g.app e).trans (g.natural _ z))

def fibre (p : Map X Y) (y : Y.obj 0) : Sub X where
  has t := p.app t = Y.constant y _
  stable u t h := (p.natural u t).trans ((congrArg (Y.act u) h).trans (Y.constant_natural _ _))

theorem to_fibre {z : Y.obj 0} {v w : (fibre p z).toSimp.obj 0} (h : Rel p v.val w.val) :
    (fibre p z).toSimp.cls v = (fibre p z).toSimp.cls w := by
  have l {a b} (j : Rel p a b) (s : (fibre p z).has a) (t : (fibre p z).has b) :
      (fibre p z).toSimp.cls ⟨a,s⟩ = (fibre p z).toSimp.cls ⟨b,t⟩ := by
    induction j with
    | step d =>
      obtain ⟨u,rfl,rfl,g⟩ := d
      have k : p.app (atEnd u 0) = z := Eq.trans s (Y.constant_zero _)
      have r := g.atEnd 0
      rw [k] at r
      exact same (X := (fibre p z).toSimp) ⟨u,r⟩
    | rev _ ih => exact (ih t s).symm
    | concat a _ ih jh =>
      have m := (Rel.fixed a).symm.trans s
      exact (ih s m).trans (jh m t)
  exact l h v.property w.property

theorem from_fibre {z : Y.obj 0} {v w : (fibre p z).toSimp.obj 0}
    (h : (fibre p z).toSimp.cls v = (fibre p z).toSimp.cls w) : Rel p v.val w.val := by
  have e : Components.Path (fibre p z).toSimp.edges v w := Quotient.exact h
  exact e.map Subtype.val (by
    rintro _ _ ⟨u,rfl,rfl⟩
    exact ⟨u.val,rfl,rfl,z,u.property⟩)

end Arc
end WeakUnits.Pasting
