module
public import WeakUnits.VerticalTests

@[expose] public section

/-! # A presheaf of simplicial sets with a varying space of parameters

A horizontal restriction is allowed to enlarge the parameter space
attached to its section. The injective condition glues the individual
Kan lifting tests, without any assumption of compatible pointwise fillers.
-/
namespace WeakUnits.Theta
open Pasting
variable {C : Cat} {X : Site.SetPre C} {Y : Simp} {T : Pre C}

structure Variable (X : Site.SetPre C) (Y : Simp) where
  space : ∀ {x}, X.obj x → Sub Y
  grow : ∀ {x y} (f : C.hom x y) (s : X.obj y), Below (space s) (space (X.res f s))

namespace Variable
variable (A B : Variable X Y)

def obj (x : C.Obj) : Simp where
  obj n := Σ s : X.obj x, {t : Y.obj n // (A.space s).has t}
  act u p := ⟨p.1,_,(A.space p.1).stable u p.2.property⟩
  ident p := Sigma.ext rfl (heq_of_eq (Subtype.ext (Y.ident p.2.val)))
  comp u v p := Sigma.ext rfl (heq_of_eq (Subtype.ext (Y.comp u v p.2.val)))

theorem elem {x n} {p q : (A.obj x).obj n} (a : p.1 = q.1) (b : p.2.val = q.2.val) :
    p = q := by
  rcases p with ⟨s,t,h⟩
  rcases q with ⟨s',t',h'⟩
  change s = s' at a
  change t = t' at b
  subst s' t'
  rfl

def total : Pre C where
  obj := A.obj
  act f := ⟨fun p => ⟨_,_,A.grow f p.1 _ p.2.property⟩,fun _ _ => rfl⟩
  ident p := A.elem (X.ident p.1) rfl
  comp f g p := A.elem (X.comp f g p.1) rfl

def Le := ∀ {x} (s : X.obj x), Below (A.space s) (B.space s)

variable {A B} (h : A.Le B)

def inc : Transform A.total B.total where
  val _ := ⟨fun p => ⟨p.1,p.2.val,h p.1 _ p.2.property⟩,fun _ _ => rfl⟩
  natural _ _ := rfl

theorem mono (x n) : Function.Injective (@Map.app _ _ ((inc h).val x) n) := by
  intro p q e
  exact A.elem (congrArg (fun t : (B.obj x).obj n => t.1) e)
    (congrArg (fun t : (B.obj x).obj n => t.2.val) e)

def part (A B : Variable X Y) {x} (s : X.obj x) : Relative.Terminal.Part (B.space s).space where
  holds t := (A.space s).has t.val
  stable u _ g := (A.space s).stable (Arrow.fromOp u) g

theorem image {x n} (p : (B.obj x).obj n) :
    ((inc h).val x).range.has p ↔ (A.space p.1).has p.2.val := by
  constructor
  · rintro ⟨q,rfl⟩
    exact q.2.property
  exact fun k => ⟨⟨p.1,p.2.val,k⟩,rfl⟩

structure Family (A : Variable X Y) (T : Pre C) where
  atSec : ∀ {x} (s : X.obj x), PartialMap (A.space s) (T.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (s : X.obj y) (t : Y.obj n) k,
    (atSec (X.res f s)).val t (A.grow f s t k) = (T.act f).app ((atSec s).val t k)

def Family.pack (a : Family A T) : Transform A.total T where
  val _ := ⟨fun p => (a.atSec p.1).val _ p.2.property,
    fun u p => (a.atSec p.1).natural u _ _⟩
  natural f p := a.natural f p.1 _ _

def unpack (a : Transform A.total T) : Family A T where
  atSec s := ⟨fun t k => (a.val _).app ⟨s,t,k⟩,fun u t k => (a.val _).natural u ⟨s,t,k⟩⟩
  natural f s t k := a.natural f ⟨s,t,k⟩

end Variable
end WeakUnits.Theta
