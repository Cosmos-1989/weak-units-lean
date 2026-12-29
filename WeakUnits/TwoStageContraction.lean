module
public import WeakUnits.ArbitraryHornCriterion
public import WeakUnits.KanMonos

@[expose] public section

/-! # A two-stage contraction criterion for a simplicial subobject -/
namespace WeakUnits.Pasting.Frobenius
open Theta (times)
open Cylinder (const)
open PathObject Horn
open Fillers (inc)
noncomputable section
variable {A B C T E X Y Z : Simp} {U R : Sub T} {n m k : Nat}

def run (f : Map T (path X)) (x : T.obj n) (t : Arrow n 1) : X.obj n :=
  (f.app x).app (t,Arrow.ident n)

theorem natural (f : Map T (path X)) (u : Arrow m n) (x : T.obj n) (t : Arrow n 1) :
    run f (T.act u x) (u.comp t) = X.act u (run f x t) :=
  (PathObject.trace f.partial).natural u (x,t) trivial

open Relative Relative.Terminal CutMaps.Nerve

theorem contracted (r s : Map T (path T))
    (finish : ∀ {m} (x : T.obj m), run r x (const 1 m) = x)
    (meet : ∀ {m} (x : T.obj m), run r x (const 0 m) = run s x (const 0 m))
    (land : ∀ {m} (x : T.obj m), U.has (run s x (const 1 m)))
    (keep : ∀ {m} (x : T.obj m) (t : Arrow m 1), U.has x →
      U.has (run r x t) ∧ U.has (run s x t)) :
    Vertical.Anodyne U.asPart := by
  intro Y D W k p
  let L := Vertical.product T.asSpace D
  let R := Vertical.box U.asPart W
  let f {m} (x : L.obj m) (t : Simplex interval m) : L.obj m :=
    (run s x.1 (Arrow.time t),x.2)
  let g {m} (x : L.obj m) (t : Simplex interval m) : L.obj m :=
    (run r x.1 (Arrow.time t),x.2)
  have a {m} (x : L.obj m) (t) (u : R.holds x) : R.holds (f x t) :=
    u.imp_left fun h => (keep _ _ h).2
  have b {m} (x : L.obj m) (t) (u : R.holds x) : R.holds (g x t) :=
    u.imp_left fun h => (keep _ _ h).1
  have l {m} (x : L.obj m) : R.holds (f x (endpoint m true)) := .inl (land x.1)
  have nf {m n} (u : Op m n) (x : L.obj n) t :
      f (L.pull u x) (CutMaps.thenMap u t) = L.pull u (f x t) :=
    Prod.ext (natural s (Arrow.fromOp u) x.1 (Arrow.time t)) rfl
  have ng {m n} (u : Op m n) (x : L.obj n) t :
      g (L.pull u x) (CutMaps.thenMap u t) = L.pull u (g x t) :=
    Prod.ext (natural r (Arrow.fromOp u) x.1 (Arrow.time t)) rfl
  have same {m} {x y : L.obj m} (d : R.holds x) (e : R.holds y) (q : x = y) :
      p.val x d = p.val y e := by cases q; rfl
  obtain ⟨z,nz,hz,_⟩ := k true L R (fun x => p.val _ (l x))
    (fun x w t => p.val _ (a x t w))
    (fun u x => (p.nat u _ (l x)).trans (same _ _ (nf u x (endpoint _ true)).symm))
    (fun u x w t => (p.nat u _ (a x t w)).trans (same _ _ (nf u x t).symm)) (fun _ _ => rfl)
  obtain ⟨w,nw,hw,_⟩ := k false L R (fun x => z x (endpoint _ false))
    (fun x h t => p.val _ (b x t h)) (fun u x => nz u x _)
    (fun u x h t => (p.nat u _ (b x t h)).trans (same _ _ (ng u x t).symm))
    (fun x h => (same (b x (endpoint _ false) h) (a x (endpoint _ false) h) (Prod.ext (meet x.1) rfl)).trans (hz x h (endpoint _ false)).symm)
  exact ⟨fun x => w x (endpoint _ true),fun u x => nw u x _,fun x h =>
    (hw x h (endpoint _ true)).trans (same _ h (Prod.ext (finish x.1) rfl))⟩

end
end WeakUnits.Pasting.Frobenius
