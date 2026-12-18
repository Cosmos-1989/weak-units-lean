module
public import WeakUnits.EndKan
public import WeakUnits.SaturatedFibration

@[expose] public section

/-! # Subspaces of a homotopy end detected on diagonal values -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

open ComponentsOf

def diagonal (E : Bifunctor J) (x : J.Obj) : Map E.hoend (E.obj x x) where
  app f := f.val (String.const x _) (Arrow.ident _) trivial
  natural := by
    intro m n u f
    exact ((E.unit _).symm.trans ((f.natural u (String.const x _) (Arrow.ident n) trivial).symm))

structure Parts (E : Bifunctor J) where
  sub : ∀ a b, Sub (E.obj a b)
  closed : ∀ a b, Closed (sub a b)
  move : ∀ {a b x y} (i : J.Hom a x) (j : J.Hom y b),
    Preserves (E.res i j) (sub x y) (sub a b)

namespace Parts
variable (S : Parts E)

def diagram : Bifunctor J where
  obj a b := (S.sub a b).toSimp
  res i j := cut _ (S.move i j)
  unit t := Subtype.ext (E.unit t.val)
  comp i j f g t := Subtype.ext (E.comp i j f g t.val)

def test : Sub E.hoend where
  has f := ∀ x, (S.sub x x).has ((diagonal E x).app f)
  stable := by
    intro n m u f h x
    rw [(diagonal E x).natural]
    exact (S.sub x x).stable u (h x)

theorem components : Closed S.test := by
  intro m n f g e h x
  let a := diagonal E x
  exact S.closed x x ((a.quotient_natural f).trans ((congrArg a.components e).trans
    (a.quotient_natural g).symm)) (h x)

theorem per_item {f : E.hoend.obj n} (h : S.test.has f) (p : String J m) (u : Arrow m n) :
    (S.sub p.first p.last).has (f.val p u trivial) := by
  let v := Arrow.pick (0 : Fin (m+1))
  have e : p.res v = String.const p.first 0 := by
    refine String.ext (fun _ _ => rfl) ?_
    intro i j a b
    exact heq_of_eq (p.unit 0 _)
  have r : (S.sub (p.res v).first (p.res v).last).has
      (f.val (p.res v) (v.comp u) trivial) := by
    rw [e]
    exact S.test.stable (v.comp u) h p.first
  refine S.closed _ _ ((E.atString p).quotient.natural v _)
    ((congrArg (S.sub p.first p.last).has (f.natural v p u trivial)).mpr ?_)
  exact S.move _ _ r

end Parts

end Bifunctor
end WeakUnits.Bar
