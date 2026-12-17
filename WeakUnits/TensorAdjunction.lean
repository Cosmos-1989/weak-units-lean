module
public import WeakUnits.EnrichedMapping
public import WeakUnits.PartialParameter

@[expose] public section

/-! # The tensor–mapping adjunction for arbitrary diagrams and partial simplicial parameters -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting (PartialMap)
variable {U V : Pasting.Sub K}
namespace Tensor

def uncurry (p : PartialMap U (X.maps T)) : Transform (X.tensor U.toSimp) T where
  val x :=
    { app := fun {n} t => ((p.val t.2.val t.2.property).val x).app (t.1,Arrow.ident n)
      natural := by
        intro m n u t
        have e := congrArg (fun q : Transform (X.tensor (simplex m)) T =>
          (q.val x).app (m := m) ((X.obj x).act u t.1,Arrow.ident m))
          (p.natural u t.2.val t.2.property)
        exact e.trans (((p.val t.2.val t.2.property).val x).natural u (t.1,Arrow.ident n)) }
  natural := by
    intro x y n f t
    exact (p.val t.2.val t.2.property).natural f (n := n) (t.1,Arrow.ident n)

def element (s : K.obj n) (g : U.has s) : Map (simplex n) U.toSimp where
  app u := ⟨_,U.stable u g⟩
  natural u v := Subtype.ext (K.comp u v s).symm

def curry (q : Transform (X.tensor U.toSimp) T) : PartialMap U (X.maps T) where
  val s g := (X.vary (element s g)).thenMap q
  natural := by
    intro m n u t h
    apply Transform.ext
    intro x k a
    exact congrArg (fun z => (q.val x).app (m := k) (a.1,z))
      (Subtype.ext (K.comp a.2 u t))

theorem uncurry_curry (q : Transform (X.tensor U.toSimp) T) : uncurry (curry q) = q := by
  apply Transform.ext
  rintro x n ⟨t,s⟩
  exact congrArg (fun z => (q.val x).app (m := n) (t,z)) (Subtype.ext (K.ident s.val))

theorem curry_uncurry (p : PartialMap U (X.maps T)) : curry (uncurry p) = p := by
  apply PartialMap.ext
  intro n t h
  apply Transform.ext
  intro x m a
  exact congrArg (fun q : Transform (X.tensor (simplex m)) T =>
    (q.val x).app (m := m) (a.1,Arrow.ident m)) (p.natural a.2 t h)

theorem uncurry_inj {p q : PartialMap U (X.maps T)} (e : uncurry p = uncurry q) : p = q :=
  (curry_uncurry p).symm.trans ((congrArg curry e).trans (curry_uncurry q))

theorem uncurry_restr (p : PartialMap V (X.maps T)) (u : Pasting.Below U V) :
    uncurry (p.restr u) = (X.vary u.embed).thenMap (uncurry p) := rfl

theorem uncurry_post (p : PartialMap U (X.maps T)) (f : Transform Y X) :
    uncurry (p.post (f.into T)) = (f.tensor _).thenMap (uncurry p) := rfl

end Tensor
end WeakUnits.Theta
