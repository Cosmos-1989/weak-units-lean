module
public import WeakUnits.LocalizedTargetWords

@[expose] public section

/-! # Replacing a map by two ends of a weak cylinder in the localization -/
namespace WeakUnits.Ordinary.Relative
universe u v
variable {C : Relative.{u,v}} {x y z : C.Obj}
/-- A weak mapping cylinder factors a map by two arrows with a
common weak retraction. Extension at the front then supplies the
localized equality at the back. -/
theorem corner {t : C.Obj} (f : C.Hom x y) (a : C.Hom x t)
    (b : C.Hom y t) (r : C.Hom t y) (w : C.weak r)
    (l : C.mul a r = f) (k : C.mul b r = C.one y) :
    C.embed.map a = C.embed.map (C.mul f b) := by
  have e : C.mul a r = C.mul (C.mul f b) r := by rw [l,C.assoc,k,C.right]
  let i := C.invert r w
  have p : C.loc.mul (C.embed.map a) i.to = C.loc.mul (C.embed.map (C.mul f b)) i.to :=
    ((C.embed.mul _ _).symm.trans (congrArg C.embed.map e)).trans (C.embed.mul _ _)
  have m := congrArg (fun u => C.loc.mul u i.inv) p
  erw [C.loc.assoc,C.loc.assoc,i.unit,C.loc.right,C.loc.right] at m
  exact m

theorem descend {t : C.Obj} (f : C.Hom x y) (a : C.Hom x t)
    (b : C.Hom y t) (r : C.Hom t y) (w : C.weak r)
    (l : C.mul a r = f) (k : C.mul b r = C.one y) (v : C.Hom t z) :
    C.embed.map (C.mul f (C.mul b v)) = C.embed.map (C.mul a v) := by
  rw [← C.assoc,C.embed.mul,← corner f a b r w l k]
  exact (C.embed.mul _ _).symm

end WeakUnits.Ordinary.Relative
