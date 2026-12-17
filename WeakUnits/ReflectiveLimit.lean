module
public import WeakUnits.ConeHomotopy

@[expose] public section

/-! # A homotopy inverse to restriction of coherent cones along a reflective full inclusion -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp}

namespace Reflect
variable {H : J.Obj → Prop} (R : Reflect J H) (P : Diagram J)

noncomputable def extend : Map (P.reindex (forget J H)).limit P.limit where
  app a :=
    { val := fun p u => (P.res (R.unit p.first)).app (a.val (p.post R.reflector) u)
      natural := by
        intro m n v p u
        exact ((P.res (R.unit p.first)).natural v (a.val (p.post R.reflector) u)).symm.trans
          ((congrArg (P.res (R.unit p.first)).app (a.natural v (p.post R.reflector) u)).trans
            ((P.comp (R.unit p.first) (R.along (p.front v)) _).trans
              ((congrArg (fun f => (P.res f).app (a.val ((p.res v).post R.reflector) (v.comp u)))
                (R.triangle (p.front v))).trans
                  (P.comp (p.front v) (R.unit _) _).symm))) }
  natural _ _ := rfl

noncomputable def onLarge :
    Homotopy (identity P.limit) ((P.restrict (forget J H)).thenMap (R.extend P)) :=
  R.compare.homotopy P

noncomputable def onSmall :
    Homotopy (identity (P.reindex (forget J H)).limit) ((R.extend P).thenMap (P.restrict (forget J H))) :=
  R.compareAt.homotopy (P.reindex (forget J H))

include R in
theorem final : HEquiv (P.restrict (forget J H)) :=
  ⟨R.extend P,.symm (.step (R.onLarge P)),.symm (.step (R.onSmall P))⟩

end Reflect
end WeakUnits.Bar
