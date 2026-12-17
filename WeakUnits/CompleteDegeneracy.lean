module
public import WeakUnits.TrackComponents

@[expose] public section

/-! # From the completeness test to a deformation relative to all identity simplices -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

open Track

structure CompleteMap (d : Map Y X) where
  back : Map X Y
  retract : ∀ {n} (t : Y.obj n), back.app (d.app t) = t
  test : Vertical.Anodyne (inside d.range d.saturation)

namespace CompleteMap
variable {d : Map Y X} (D : CompleteMap d)

def incl (V : Sub X) : PartialMap V X := ⟨fun t _ => t,fun _ _ _ => rfl⟩

def image (d : Map Y X) (D : CompleteMap d) (V : Sub X) : PartialMap V X :=
  ((incl V).post D.back).post d

structure Deformation where
  move : PartialMap (line d.saturation) X
  start : along move 0 = incl d.saturation
  finish : along move 1 = image d D d.saturation
  fixed : ∀ {n} (t : Y.obj n) (u : Arrow n 1),
    move.val (m := n) (d.app t,u) (d.sat t) = d.app t

theorem deforms (h : KanObject X) : Nonempty D.Deformation := by
  let p := cylinder (incl d.range)
  have e : along p 1 = (image d D d.saturation).restr d.inside_sat := by
    apply PartialMap.ext
    rintro n _ ⟨s,rfl⟩
    exact congrArg d.app (D.retract s).symm
  obtain ⟨q,r,a,b⟩ := extend_both h d.inside_sat D.test p (incl d.saturation) _ rfl e
  exact ⟨⟨q,a,b,fun t u => val_eq r (d.app t,u) ⟨t,rfl⟩⟩⟩

namespace Deformation
variable {D} (H : D.Deformation)

def motion (p : PartialMap V X) (s : ∀ {n} (t : K.obj n) (v : V.has t), d.saturation.has (p.val t v)) :
    PartialMap (line V) X where
  val t h := H.move.val (p.val t.1 h,t.2) (s t.1 h)
  natural := by
    intro m n u t h
    have go (w : X.obj m) (l : d.saturation.has w) (e : w = X.act u (p.val t.1 h)) :
        H.move.val (m := m) (w,u.comp t.2) l =
          X.act u (H.move.val (p.val t.1 h,t.2) (s t.1 h)) := by
      subst w
      exact H.move.natural u (p.val t.1 h,t.2) (s t.1 h)
    exact go _ _ (p.natural u t.1 h)

theorem start_motion (p : PartialMap V X) (s) :
    along (H.motion p s) 0 = p :=
  PartialMap.ext fun t h => val_eq H.start (p.val t h) (s t h)

theorem end_motion (p : PartialMap V X) (s) :
    along (H.motion p s) 1 = (p.post D.back).post d :=
  PartialMap.ext fun t h => val_eq H.finish (p.val t h) (s t h)

theorem constant_motion (p : PartialMap V X) (s) (t : K.obj n) (h : V.has t)
    (u : Arrow n 1) (l : d.range.has (p.val t h)) :
    (H.motion p s).val (m := n) (t,u) h = p.val t h := by
  have g (x : X.obj n) (v : d.saturation.has x) (a : d.range.has x) :
      H.move.val (m := n) (x,u) v = x := by
    obtain ⟨y,rfl⟩ := a
    exact H.fixed y u
  exact g _ _ l

end Deformation
end CompleteMap
end WeakUnits.Pasting
