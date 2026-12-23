module
public import WeakUnits.InertFibrant

@[expose] public section

/-! # Extension by the empty space on a sieve of objects -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {U : Subsite W} {P Q : Space U.arrows} {T : Space W} {x y : C.Obj}

def Crible (U : Subsite W) :=
  ∀ {x y} (f : C.hom x y), W.has f → U.mem y → U.mem x

namespace Crible
structure Entry (P : Space U.arrows) (x : C.Obj) (n : Nat) where
  inside : U.mem x
  val : (P.obj ⟨x,inside⟩).obj n

def fibre (P : Space U.arrows) (x : C.Obj) : Simp where
  obj n := Entry P x n
  act a p := ⟨p.inside,(P.obj _).act a p.val⟩
  ident p := congrArg (Entry.mk p.inside) ((P.obj _).ident p.val)
  comp a b p := congrArg (Entry.mk p.inside) ((P.obj _).comp a b p.val)

variable (h : Crible U)

def extend (P : Space U.arrows) : Space W where
  obj := fibre P
  act f k := {
    app p := ⟨h f k p.inside,(P.act (x := ⟨_,h f k p.inside⟩) (y := ⟨_,p.inside⟩) f k).app p.val⟩
    natural a p := congrArg (Entry.mk _) ((P.act (x := ⟨_,h f k p.inside⟩) (y := ⟨_,p.inside⟩) f k).natural a p.val) }
  ident p := congrArg (Entry.mk _) (P.ident p.val)
  comp f g u v t := congrArg (Entry.mk _) (P.comp (x := ⟨_,h f u (h g v t.inside)⟩) (y := ⟨_,h g v t.inside⟩)
    (z := ⟨_,t.inside⟩) f g u v t.val)

def map (a : Mor P Q) : Mor (h.extend P) (h.extend Q) where
  val x := {
    app t := ⟨t.inside,(a.val ⟨x,t.inside⟩).app t.val⟩
    natural b t := congrArg (Entry.mk _) ((a.val _).natural b t.val) }
  natural f k t := congrArg (Entry.mk _) (a.natural (x := ⟨_,h f k t.inside⟩) (y := ⟨_,t.inside⟩) f k t.val)

def toLarge (a : Mor P (T.pull U.root)) : Mor (h.extend P) T where
  val x := {
    app t := (a.val ⟨x,t.inside⟩).app t.val
    natural u p := (a.val _).natural u p.val }
  natural f k t := a.natural (x := ⟨_,h f k t.inside⟩) (y := ⟨_,t.inside⟩) f k t.val

theorem mono {a : Mor P Q} (k : a.Monic) : (h.map a).Monic := by
  rintro x m ⟨u,s⟩ ⟨v,t⟩ e
  exact congrArg (Entry.mk u) (k ⟨x,u⟩ m (Entry.mk.inj e))

end Crible

end Augmented
end
end WeakUnits.Theta.Positive
