module
public import WeakUnits.ConstantDiagonal
public import WeakUnits.MapsOnFibres

@[expose] public section

/-! # The constant-diagram comparison in every fibre of a bisimplicial map -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

namespace Constant
open Skeleta (sk Onto)
open Track (line mono frame along cylinder)
open Cylinder (const)
noncomputable section

open Arc (fibre)
variable {q : Transform X Y} {z : (Y.obj 0).obj 0}

theorem remain (u : Arrow a m) (z : (Y.obj 0).obj 0) :
    (Y.act u).app ((repeats Y m).app z) = (repeats Y a).app z := Y.comp u (Arrow.drop m) z

def fixed (q : Transform X Y) (z : (Y.obj 0).obj 0) : Pre delta where
  obj m := (fibre (q.val m) ((repeats Y m).app z)).toSimp
  act u := Over.map _ _ (f := X.act u) (g := Y.act u) (q.natural u) (remain u z)
  ident t := Subtype.ext (X.ident t.val)
  comp u v t := Subtype.ext (X.comp u v t.val)

def forget (q : Transform X Y) (z : (Y.obj 0).obj 0) : Transform (fixed q z) X where
  val _ := (fibre _ _).incl
  natural _ _ := rfl

def atVertex (A : Pre delta) (z : (Y.obj 0).obj 0) : Transform A Y where
  val m := ⟨fun _ => (Y.obj m).constant ((repeats Y m).app z) _,
    fun u _ => ((Y.obj m).constant_natural _ u).symm⟩
  natural u _ := (Over.const_eq (g := Y.act u) (remain u z) _).symm

theorem fixed_injective (h : Injective q) (z : (Y.obj 0).obj 0) :
    InjectiveFibrant (fixed q z) := by
  intro A B i a v p
  obtain ⟨t,l,r⟩ := h i a v (p.thenMap (forget q z)) (atVertex B z)
    (Transform.ext fun m _ x => ((p.val m).app x).property)
  exact ⟨⟨fun m => ⟨fun x => ⟨(t.val m).app x,SmallObject.apply_eq r x⟩,
    fun u x => Subtype.ext ((t.val m).natural u x)⟩,
    fun u x => Subtype.ext (t.natural u x)⟩,
    Transform.ext fun _ _ x => Subtype.ext (SmallObject.apply_eq l x)⟩

def relative (q : Transform X Y) (m : Nat) :=
  Fork.pair (f := q.val 0) (g := initial Y m) (initial X m) (q.val m) (q.natural (Arrow.pick 0))

theorem on_fixed (h : Injective q) (k : KanFibration (diagMap q))
    (v : ∀ m, TrivialFibration (relative q m)) (z : (Y.obj 0).obj 0) :
    HEquiv (embed (fixed q z)) :=
  comparison (fun m => Over.trivial (q.val m) (q.val 0) (f := initial X m) (g := initial Y m)
    (q.natural (Arrow.pick 0)) (remain (Arrow.pick 0) z) (v m))
    (object_kan (fixed_injective h z) 0) (Over.kan _ k z)

end
end Constant

end Bisimplex
end WeakUnits.Theta
