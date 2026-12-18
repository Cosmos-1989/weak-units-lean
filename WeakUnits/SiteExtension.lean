module
public import WeakUnits.FullSite

@[expose] public section

/-! # Extending any intrinsic presheaf on a full subcategory by compatible families -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Subsite
variable {S : Subsite W} (Y : Space S.arrows)

structure Family (x : C.Obj) (n : Nat) where
  val : ∀ a : Slice S.root x, (Y.obj a.src).obj n
  compat : ∀ {a b : Slice S.root x} (f : Slice.To a b),
    (Y.act f.leg f.mem).app (val b) = val a

theorem Family.ext {a b : Family Y x n} (h : ∀ p, a.val p = b.val p) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

def family (x : C.Obj) : Simp where
  obj := Family Y x
  act u a :=
    { val := fun p => (Y.obj p.src).act u (a.val p)
      compat := fun f => ((Y.act f.leg f.mem).natural u _).trans
        (congrArg ((Y.obj _).act u) (a.compat f)) }
  ident _ := Family.ext Y fun _ => (Y.obj _).ident _
  comp u v _ := Family.ext Y fun _ => (Y.obj _).comp u v _

def extend : Space W where
  obj := family Y
  act f h :=
    { app := fun a =>
        { val := fun p => a.val (p.push f h)
          compat := fun k => a.compat ((Slice.post S.root f h).map k) }
      natural := fun _ _ => rfl }
  ident := by
    intro x n a
    apply Family.ext
    intro p
    have e (g : C.hom p.src.val x) (h : W.has g) (w : g = p.arrow) :
        a.val ⟨p.src,g,h⟩ = a.val p := by subst g; rfl
    exact e _ _ (C.right _)
  comp := by
    intro x y z n f g h k a
    apply Family.ext
    intro p
    have e {r s : C.hom p.src.val z} (u : W.has r) (v : W.has s) (w : r = s) :
        a.val ⟨p.src,r,u⟩ = a.val ⟨p.src,s,v⟩ := by cases w; rfl
    exact e _ _ (C.assoc _ _ _)

def tip (S : Subsite W) (x : S.cat.Obj) : Slice S.root x.val :=
  ⟨x,C.unit _,W.unit _⟩

def assemble : Mor Y ((extend Y).pull S.root) where
  val x :=
    { app := fun t =>
        { val := fun p => (Y.act (x := p.src) (y := x) p.arrow p.pos).app t
          compat := by
            intro a b f
            refine (Y.comp (x := a.src) (y := b.src) (z := x) f.leg b.arrow f.mem b.pos t).trans ?_
            have e {r s : S.cat.hom a.src x} (u : S.arrows.has r) (v : S.arrows.has s) (w : r = s) :
                (Y.act r u).app t = (Y.act s v).app t := by cases w; rfl
            exact e _ _ f.comm }
      natural := fun u t => Family.ext Y fun p =>
        (Y.act (x := p.src) (y := x) p.arrow p.pos).natural u t }
  natural := by
    intro x y n f h t
    exact Family.ext Y fun p => Y.comp (x := p.src) p.arrow f p.pos h t

def evaluate : Mor ((extend Y).pull S.root) Y where
  val x := ⟨fun a => a.val (tip S x),fun _ _ => rfl⟩
  natural := by
    intro x y n f h t
    exact (t.compat (a := (tip S x).push f h) (b := tip S y)
      ⟨f,h,(C.right _).trans (C.left _).symm⟩).symm

theorem section_left : (assemble Y).seq (evaluate Y) = Y.id :=
  Mor.ext fun _ _ t => Y.ident t

theorem section_right : (evaluate Y).seq (assemble Y) = ((extend Y).pull S.root).id :=
  Mor.ext fun x _ a => Family.ext Y fun p =>
    a.compat (a := p) (b := tip S x) ⟨p.arrow,p.pos,C.right _⟩

end Subsite

end Positive
end WeakUnits.Theta
