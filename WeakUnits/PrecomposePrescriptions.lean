module
public import WeakUnits.PrecomposeTransport
public import WeakUnits.LocalizedPointTransport

@[expose] public section

/-! # Take a strict assignment back along a relative functor without changing its edge values -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {G : RelFun D E} {k : Ids D} {l : Ids E} {d : WeakLaws E}
    {s : D.Obj → E.Obj} {w : ∀ a, E.Hom (G.obj a) (s a)} {e : ∀ a, E.weak (w a)}
open Vertices (Transport includeObj path)
variable (F : RelFun C D) (h : Ids C) (T : Transport G k l d s w e)
theorem Vertices.Transport.reindex_image {x y : C.Obj} (f : C.Hom x y) :
    (T.reindex F h).image f = T.image (F.map f) :=
  congrArg ((T.action (F.obj x) (F.obj y)).app (p := ()) (k := 0)) (action_point F h k f 0)

namespace Edges
variable (M : Assignment D E s)
def Assignment.reindex : Assignment C E (s ∘ F.obj) where
  map f := M.map (F.map f)
  unit x := by rw [F.one,M.unit]; rfl

theorem Prescribes.reindex (p : Prescribes T M) :
    Prescribes (T.reindex F h) (M.reindex F) :=
  fun f => (T.reindex_image F h f).trans (p (F.map f))

theorem Admissible.reindex (p : Admissible T M) :
    Admissible (T.reindex F h) (M.reindex F) := by
  intro x y f
  rw [T.reindex_image F h f]
  exact p (F.map f)

theorem reindex_equivalence (p : Prescribes T M) (r : Equivalence F) (q : Equivalence G) :
    Prescribes (T.reindex F h) (M.reindex F) ∧ Invertible (T.reindex F h).sent ∧
      DK (T.reindex F h).sent ∧ ∀ x y : C.Obj, Invertible ((T.reindex F h).action x y) :=
  ⟨p.reindex F h T M,(T.reindex F h).invertible (r.comp q),(T.reindex F h).dk (r.comp q),
    (T.reindex F h).mapping (r.comp q)⟩
end Edges

end
end WeakUnits.Rezk.Kan.MG
