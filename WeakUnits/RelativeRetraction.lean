module
public import WeakUnits.EdgeCompression
public import WeakUnits.CompleteDegeneracy

@[expose] public section

/-! # Deformation to the image of a degeneracy over the same base simplex -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

open Track
namespace Degeneracy
variable {d : Map Y X} {p : Map X Z} {r : Map X Y} {e : Map B A} {s : Map A B}
    {i : Map A X} {j : Map B Y}

structure OverBase (d : Map Y X) (r : Map X Y) (p : Map X Z) : Prop where
  split : ∀ {n} (y : Y.obj n), r.app (d.app y) = y
  vertical : ∀ {n} (x : X.obj n), p.app (d.app (r.app x)) = p.app x
  kan : KanFibration p
  test : Vertical.Anodyne (inside d.range d.saturation)

structure Deform (d : Map Y X) (r : Map X Y) (p : Map X Z) where
  run : PartialMap (line d.saturation) X
  start : ∀ {n} (x : X.obj n) a, run.val (m := n) (x,const 0 n) a = d.app (r.app x)
  finish : ∀ {n} (x : X.obj n) a, run.val (m := n) (x,const 1 n) a = x
  still : ∀ {n} (x : X.obj n) (a : d.saturation.has x) (t : Arrow n 1), p.app (run.val (m := n) (x,t) a) = p.app x
  fixed : ∀ {n} (y : Y.obj n) (t : Arrow n 1),
    run.val (m := n) (d.app y,t) (d.sat y) = d.app y

theorem deform (k : OverBase d r p) : Nonempty (Deform d r p) := by
  let a := Arc.onSub (r.thenMap d) d.saturation
  let b := Arc.onSub (identity X) d.saturation
  let q := cylinder (Arc.onSub (identity X) d.range)
  have l : along q 0 = a.restr d.inside_sat := by
    apply PartialMap.ext
    rintro n _ ⟨y,rfl⟩
    exact congrArg d.app (k.split y).symm
  obtain ⟨w,h,g,t,m⟩ := lift_both k.kan d.inside_sat k.test q a b
    (cylinder (Arc.onSub p d.saturation)) l rfl rfl
    (PartialMap.ext fun x _ => k.vertical x) rfl
  exact ⟨⟨w,fun x u => val_eq g x u,fun x u => val_eq t x u,fun x u z =>
    val_eq m (x,z) u,fun y z => val_eq h (d.app y,z) ⟨y,rfl⟩⟩⟩

structure Full (i : Map A X) (p : Map X Z) : Prop where
  mono : ∀ n, Function.Injective (@i.app n)
  includeFibre : ∀ {n} (x : A.obj n) (t : X.obj n), p.app t = p.app (i.app x) →
    ∃ y, i.app y = t

def inverseImage (i : Map A X) (V : Sub X) : Sub A where
  has t := V.has (i.app t)
  stable u t g := (i.natural u t).symm ▸ V.stable u g

structure Square (i : Map A X) (j : Map B Y) (d : Map Y X) (r : Map X Y) (e : Map B A)
    (s : Map A B) : Prop where
  down : ∀ {n} (b : B.obj n), i.app (e.app b) = d.app (j.app b)
  back : ∀ {n} (a : A.obj n), j.app (s.app a) = r.app (i.app a)
end Degeneracy
end WeakUnits.Pasting
