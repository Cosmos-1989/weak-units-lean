module
public import WeakUnits.IntervalHull

@[expose] public section

/-! # Finality of the full subcategory of consecutive outer intervals -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

variable {a b c : Chart F S}

theorem uniqueness (v : consecutive b) (f g : Slice.To (hull a) b)
    (e : (join a).mul f = (join a).mul g) : f = g := by
  have h : f.leg.1.comp (Hom.outer b.arrow) = g.leg.1.comp (Hom.outer b.arrow) :=
    congrArg Hom.outer (f.comm.trans g.comm.symm)
  have s : D.mul (D.unit _) f.leg.2 = D.mul (D.unit _) g.leg.2 :=
    congrArg (fun k : Slice.To a b => k.leg.2) e
  exact Slice.To.ext (Prod.ext (Support.Ordinal.mono v h)
    ((D.left _).symm.trans (s.trans (D.left _))))

theorem initial (v : consecutive b) (f : Slice.To a b) :
    ∃ g : Slice.To (hull a) b, (join a).mul g = f ∧ ∀ h, (join a).mul h = f → h = g := by
  obtain ⟨d,m,l,_⟩ := inside v f
  let g : Slice.To (hull a) b :=
    ⟨(d,f.leg.2),⟨increasing m,f.mem.2⟩,triangle v f m l⟩
  have e : (join a).mul g = f := Slice.To.ext (Prod.ext l (D.left _))
  exact ⟨g,e,fun h k => uniqueness v h g (k.trans e.symm)⟩

noncomputable def intervals (F : Index V W) (S : Shape C) :
    Bar.Reflect (Slice.cat (next F) S) consecutive :=
  ⟨hull,solid,join,fun v f => initial v f⟩

theorem leg_inert (f : Slice.To a b) (u : consecutive a) (v : consecutive b) : Inert f.leg.1 :=
  inert_cancel v ((congrArg Inert (congrArg Hom.outer f.comm)).mpr u)

end Rect
end Positive
end WeakUnits.Theta
