module
public import WeakUnits.EndAssembly

@[expose] public section

/-! # A simplicial model of the homotopy end and its partial parameter adjunction -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

theorem Family.ext {a b : E.Family U}
    (h : ∀ {n} (p : String J n) t g, a.val p t g = b.val p t g) : a = b := by
  cases a
  cases b
  cases funext fun n => funext fun p => funext fun t => funext (@h n p t)
  rfl

def Family.pre (a : E.Family (full X)) (g : Map Y X) : E.Family (full Y) where
  val p t _ := a.val p (g.app t) trivial
  natural u p t _ := by erw [a.natural u p (g.app t) trivial,g.natural]

def hoend (E : Bifunctor J) : Simp where
  obj n := E.Family (full (simplex n))
  act u a := a.pre (simplexMap u)
  ident _ := rfl
  comp _ _ _ := rfl

def Family.post (a : E.Family U) (f : NatMap E F) : F.Family U where
  val p t h := (f.on p).app (a.val p t h)
  natural u p t h := ((f.on p).natural u _).symm.trans
    ((congrArg (f.on p).app (a.natural u p t h)).trans (f.comm p u _))

def NatMap.induce (f : NatMap E F) : Map E.hoend F.hoend :=
  ⟨fun a => a.post f,fun _ _ => rfl⟩

def Family.decode (a : PartialMap U E.hoend) : E.Family U where
  val p t h := (a.val t h).val p (Arrow.ident _) trivial
  natural := by
    intro m n u p t h
    exact ((a.val t h).natural u p (Arrow.ident n) trivial).trans
      (congrArg (fun b : E.Family (full (simplex m)) =>
        (E.move p u).app (b.val (p.res u) (Arrow.ident m) trivial)) (a.natural u t h).symm)

def Family.encode (a : E.Family U) : PartialMap U E.hoend where
  val t h :=
    { val := fun p v _ => a.val p (X.act v t) (U.stable v h)
      natural := by
        intro m n u p v _
        refine (a.natural u p _ (U.stable v h)).trans ?_
        have eq {x y : X.obj m} (g : U.has x) (b : U.has y) (e : x = y) :
            a.val (p.res u) x g = a.val (p.res u) y b := by subst y; rfl
        exact congrArg _ (eq _ _ (X.comp u v t)) }
  natural := by
    intro m n u t h
    apply ext
    intro k p v _
    have eq {x y : X.obj k} (g : U.has x) (b : U.has y) (e : x = y) :
        a.val p x g = a.val p y b := by subst y; rfl
    exact eq _ _ (X.comp v u t)

theorem Family.decode_encode (a : E.Family U) : decode a.encode = a := by
  apply ext
  intro n p t h
  have eq {x y : X.obj n} (g : U.has x) (b : U.has y) (e : x = y) :
      a.val p x g = a.val p y b := by subst y; rfl
  exact eq _ _ (X.ident t)

theorem Family.encode_decode (a : PartialMap U E.hoend) : (decode a).encode = a :=
  PartialMap.ext fun t h => Family.ext fun p v _ =>
    congrArg (fun b : E.Family (full (simplex _)) => b.val p (Arrow.ident _) trivial)
      (a.natural v t h)

end Bifunctor
end WeakUnits.Bar
