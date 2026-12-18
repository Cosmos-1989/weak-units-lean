module
public import WeakUnits.CechAnchors
public import WeakUnits.BoundaryLifting

@[expose] public section

/-! # Descent of trivial fibrations through surjective Kan base changes -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace BaseChange
variable {p : Map X Y} {q : Map A B} {i : Map X A} {j : Map Y B}

structure Pull (p : Map X Y) (q : Map A B) (i : Map X A) (j : Map Y B) : Prop where
  square : ∀ {n} (x : X.obj n), q.app (i.app x) = j.app (p.app x)
  lift : ∀ {n} (a : A.obj n) (y : Y.obj n), q.app a = j.app y →
    ∃ x : X.obj n, i.app x = a ∧ p.app x = y
  one : ∀ {n} {x x' : X.obj n}, i.app x = i.app x' → p.app x = p.app x' → x = x'

def Covers (i : Map X A) := KanFibration i ∧ Function.Surjective (@i.app 0)

theorem Covers.simplex (v : Covers i) (p : PartialMap (full (simplex n)) A) :
    ∃ a : PartialMap (full (simplex n)) X, a.post i = p := by
  let b := Transport.anchors v.1 v.2
  let y := p.val (Arrow.ident n) trivial
  let t := b.choose y 0
  exact ⟨⟨fun u _ => X.act u t,fun u r _ => (X.comp u r t).symm⟩,PartialMap.ext fun u _ =>
    (i.natural u t).trans ((congrArg (A.act u) (b.over y 0)).trans
      (p.natural u (Arrow.ident n) trivial).symm)⟩

theorem Pull.descent (s : Pull p q i j) (v : Covers j) (h : TrivialFibration p) :
    TrivialFibration q := by
  apply Skeleta.trivial_iff.mpr
  intro n a b e
  obtain ⟨w,rfl⟩ := v.simplex b
  have l {m} (t : Arrow m n) (g : (Skeleta.boundary n).has t) :=
    s.lift (a.val t g) (w.val t trivial) (val_eq e t g)
  let r : PartialMap (Skeleta.boundary n) X :=
    { val := fun t g => (l t g).choose
      natural := fun u t g => s.one
        ((l _ _).choose_spec.1.trans ((a.natural u t g).trans
          ((congrArg (A.act u) (l t g).choose_spec.1.symm).trans (i.natural u _).symm)))
        ((l _ _).choose_spec.2.trans ((w.natural u t trivial).trans
          ((congrArg (Y.act u) (l t g).choose_spec.2.symm).trans (p.natural u _).symm))) }
  obtain ⟨t,g,d⟩ := h (Skeleta.attachBoundary n) r w (PartialMap.ext fun x u => (l x u).choose_spec.2)
  exact ⟨t.post i,PartialMap.ext fun x u => (congrArg i.app (val_eq g x u)).trans
    (l x u).choose_spec.1,PartialMap.ext fun x u =>
      (s.square _).trans (congrArg j.app (val_eq d x u))⟩
end BaseChange
end WeakUnits.Pasting
