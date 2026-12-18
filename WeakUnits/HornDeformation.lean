module
public import WeakUnits.SimplicialHorn

@[expose] public section

/-! # Cylinder lifting at both ends gives all horn extensions -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

open Relative Relative.Terminal CutMaps.Nerve

theorem cone_anodyne (U : Sub (simplex n)) (h : i ≤ n)
    (keep : ∀ {m} {v : Arrow m n} (t : Arrow m 1), U.has v →
      U.has (retract v t h) ∧ U.has (restore v t i))
    (base : ∀ {m} (v : Arrow m n), U.has (retract v (const 1 _) h)) :
    Vertical.Anodyne (inside U (full _)) := by
  intro T D E k p
  let L := Vertical.product (full (simplex n)).space D
  let R := Vertical.box (inside U (full _)) E
  let f {m} (x : L.obj m) (t : Simplex interval m) : L.obj m :=
    (⟨retract x.1.val (Arrow.time t) h,trivial⟩,x.2)
  let g {m} (x : L.obj m) (t : Simplex interval m) : L.obj m :=
    (⟨restore x.1.val (Arrow.time t) i,trivial⟩,x.2)
  have a {m} (x : L.obj m) (t) (u : R.holds x) : R.holds (f x t) :=
    u.imp_left fun r => (keep _ r).1
  have b {m} (x : L.obj m) (t) (u : R.holds x) : R.holds (g x t) :=
    u.imp_left fun r => (keep _ r).2
  have l {m} (x : L.obj m) : R.holds (f x (endpoint m true)) := .inl (base _)
  obtain ⟨z,nz,hz,_⟩ := k true L R (fun x => p.val _ (l x))
    (fun x w t => p.val _ (a x t w)) (fun u _ => p.nat u _ _) (fun u _ _ _ => p.nat u _ _)
    (fun _ _ => rfl)
  obtain ⟨w,nw,hw,_⟩ := k false L R (fun x => z x (endpoint _ false))
    (fun x r t => p.val _ (b x t r)) (fun u x => nz u x _) (fun u _ _ _ => p.nat u _ _)
    (fun x r => (hz x r (endpoint _ false)).symm)
  exact ⟨fun x => w x (endpoint _ true),fun u x => nw u x _,fun x r => hw x r _⟩

theorem anodyne (q : 0 < n) (h : i ≤ n) :
    Vertical.Anodyne (inside (horn n i) (full _)) :=
  cone_anodyne _ h (fun t p => stays t p h) (fun v => land v h q)

theorem fills {p : Map X Y} (k : KanFibration p) : Fills p :=
  fun _ _ q h => k _ (anodyne q h)

end Horn
end WeakUnits.Pasting
