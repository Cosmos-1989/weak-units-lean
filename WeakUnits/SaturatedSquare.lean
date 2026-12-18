module
public import WeakUnits.ComponentComparison

@[expose] public section

/-! # Derived images are invariant in a square of homotopy equivalences -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace ComponentsOf
variable {S : Sub X} {T : Sub Y} {R : Sub B} {f : Map X Y}

open Degeneracy (inject)
variable {g : Map A B} {i : Map X A} {j : Map Y B}

theorem saturated (f : Map X Y) : Closed f.saturation := by
  rintro _ _ _ _ h ⟨c,u⟩
  exact ⟨c,u.trans h⟩

theorem image_at {y : Y.obj n} (h : f.saturation.has y) :
    ∃ x : X.obj 0, Y.cls (f.app x) = Y.quotient.app y := by
  obtain ⟨c,e⟩ := h
  obtain ⟨x,rfl⟩ := X.quotient_onto 0 c
  exact ⟨x,(Y.quotient_zero _).symm.trans ((f.quotient_natural _).trans e)⟩

theorem image_zero {y : Y.obj 0} :
    f.saturation.has y ↔ ∃ x : X.obj 0, Y.cls (f.app x) = Y.cls y :=
  ⟨fun h => let ⟨x,e⟩ := image_at h; ⟨x,e.trans (Y.quotient_zero _)⟩,
    fun ⟨x,e⟩ => ⟨X.cls x,e.trans (Y.quotient_zero y).symm⟩⟩

theorem move_image (e : ∀ {n} (t : X.obj n), j.app (f.app t) = g.app (i.app t)) :
    Preserves j f.saturation g.saturation := by
  intro n y h
  obtain ⟨x,r⟩ := image_at h
  exact ⟨A.cls (i.app x),(congrArg B.cls (e x).symm).trans ((congrArg j.components r).trans
    (j.quotient_natural _).symm)⟩

theorem image_iff (e : ∀ {n} (t : X.obj n), j.app (f.app t) = g.app (i.app t))
    (a : HEquiv i) (b : HEquiv j) (y : Y.obj n) :
    g.saturation.has (j.app y) ↔ f.saturation.has y := by
  refine ⟨fun h => ?_,move_image e⟩
  let v := Y.act (Arrow.pick 0) y
  have d : g.saturation.has (j.app v) :=
    (congrArg g.saturation.has (j.natural (Arrow.pick 0) y)).mpr (g.saturation.stable _ h)
  obtain ⟨z,l⟩ := image_zero.mp d
  obtain ⟨x,w⟩ := a.onto z
  exact ⟨X.cls x,b.one ((congrArg B.cls (e x)).trans ((congrArg g.components w).trans l))⟩

theorem inject_iff (e : ∀ {n} (t : X.obj n), j.app (f.app t) = g.app (i.app t))
    (a : HEquiv i) (b : HEquiv j) : HEquiv (inject f) ↔ HEquiv (inject g) := by
  have k := equiv b (saturated f) (saturated g) (image_iff e a b)
  have z : (inject f).thenMap (cut j (move_image e)) = i.thenMap (inject g) :=
    Map.ext fun x => Subtype.ext (e x)
  constructor
  · intro q
    exact HEquiv.cancel_left a ((congrArg HEquiv z).mp (q.comp k))
  intro q
  exact HEquiv.cancel_right k ((congrArg HEquiv z).mpr (a.comp q))

end ComponentsOf
end WeakUnits.Pasting
