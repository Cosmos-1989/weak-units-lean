module
public import WeakUnits.TopInputValues

@[expose] public section

/-! # Families of top inputs with prescribed moving boundaries -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

variable {a b c : (siteCat n).Obj} {Y : Pre (siteCat n)}
namespace TopInputs
variable {m k : Nat} {s : Label ((bound n).sk c) (Y.level m)}
open Pasting (Sub PartialMap val_eq)
variable {K : Simp} {U V : Sub K} (r : c ≠ (siteCat n).pt)
    {d : PartialMap V (space ((bound n).sk c) Y)}

structure Family (d : PartialMap V (space ((bound n).sk c) Y)) where
  atPort : Port c → PartialMap V (Y.obj (peak n))
  sides : ∀ i, (atPort i).post (evaluate Y ((bound n).sk (peak n))) =
    d.post (((bound n).right Y).act i.val)

namespace Family
variable (F : Family d)

def values (t : K.obj m) (v : V.has t) : Values (Y := Y) (d.val t v) :=
  ⟨fun i => (F.atPort i).val t v,fun i => val_eq (F.sides i) t v⟩

def assemble : PartialMap V (space (union c) Y) where
  val t v := (F.values t v).glued r
  natural := by
    intro m k u t h
    apply Label.ext
    intro a f g
    let p := F.values (K.act u t) (V.stable u h)
    let q := F.values t h
    change p.read r f g = (Y.obj a).act u (q.read r f g)
    by_cases w : low n a
    · exact (p.on_low r f w).trans ((Label.at_eq (d.natural u t h) f
        ((bound n).source f w)).trans (congrArg ((Y.obj a).act u) (q.on_low r f w).symm))
    obtain ⟨rfl,i⟩ := (inputs r f w).mp g
    exact (p.on_top r ⟨f,i⟩).trans (((F.atPort ⟨f,i⟩).natural u t h).trans
      (congrArg ((Y.obj _).act u) (q.on_top r ⟨f,i⟩).symm))

theorem low_value (t : K.obj m) (h : V.has t) {x} (f : (siteCat n).hom x c)
    (g : ((bound n).sk c).has f) :
    ((F.assemble r).val t h).val f (.inr g) = (d.val t h).val f g :=
  (F.values t h).on_low r f ((skeleton f r).mp g)

end Family

end TopInputs
end
end WeakUnits.Theta.Positive.PureSite
