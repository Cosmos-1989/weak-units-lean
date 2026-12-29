module
public import WeakUnits.ConstantFrameLift

@[expose] public section

/-! # Families with fibrant pullbacks under split monomorphisms and their fibres -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)

structure Family (X : Pre C) (S : Simp) where
  proj : Transform X (constant C S)
  kan : ∀ x, KanFibration (proj.val x)
  action : ∀ {x y} (r : C.hom x y) (d : C.hom y x),
    C.mul r d = C.unit x → KanFibration (X.act r)

namespace Family
variable (p : Family X S)

def fibre (s : S.obj 0) : Pre C where
  obj x := (Pasting.Arc.fibre (p.proj.val x) s).toSimp
  act a := Pasting.Over.map _ _ (f := X.act a) (g := Pasting.identity S)
    (fun t => p.proj.natural a t) rfl
  ident t := Subtype.ext (X.ident t.val)
  comp a b t := Subtype.ext (X.comp a b t.val)

def includeFibre (s : S.obj 0) : Transform (p.fibre s) X where
  val _ := (Pasting.Arc.fibre _ s).incl
  natural _ _ := rfl

include p in
theorem total_kan (k : KanObject S) (x : C.Obj) : KanObject (X.obj x) :=
  KanFibration.domain (p.kan x) k

theorem fibre_kan (s : S.obj 0) (x : C.Obj) : KanObject ((p.fibre s).obj x) :=
  Pasting.Over.kan (p.proj.val x) (p.kan x) s

theorem along (k : KanObject S) (a : C.hom x y)
    (e : ∀ s, HEquiv ((p.fibre s).act a)) : HEquiv (X.act a) :=
  Pasting.MappingPath.by_fibres (p.proj.val y) (p.proj.val x)
    (f := X.act a) (g := Pasting.identity S) (fun t => p.proj.natural a t)
    (p.kan y) (p.kan x) k k ⟨Pasting.identity _,.refl _,.refl _⟩ e

end Family

namespace Outer
open Prolong.Full.InnerIndex (lane)
variable {T : Pre (delta C)} (p : Family T S)

def row (m : Nat) : Family (lane T m) S where
  proj := ⟨fun x => p.proj.val (m,x),fun {x y _} a t =>
    p.proj.natural (x := (m,x)) (y := (m,y)) (Arrow.ident m,a) t⟩
  kan x := p.kan (m,x)
  action {x y} r d e := p.action (x := (m,x)) (y := (m,y))
    (Arrow.ident m,r) (Arrow.ident m,d) (Prod.ext rfl e)

theorem fibre_row (m : Nat) (s : S.obj 0) :
    (row p m).fibre s = lane (p.fibre s) m := rfl

theorem globular (k : KanObject S) (g : ∀ s, Globular (p.fibre s)) : Globular T :=
  fun x => Family.along (C := delta C) (x := (0,x)) (y := (0,C.pt)) p k
    (Arrow.ident 0,C.last x) (fun s => g s x)

end Outer

end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
