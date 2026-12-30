module
public import WeakUnits.PrescribedEdgeTheorem

@[expose] public section

/-! # Reindex the prescribed vertex tracks along a relative functor -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {G : RelFun D E} {k : Ids D} {l : Ids E} {d : WeakLaws E}
    {s : D.Obj → E.Obj} {w : ∀ a, E.Hom (G.obj a) (s a)} {e : ∀ a, E.weak (w a)}
open Vertices (Transport includeObj path)
variable (F : RelFun C D) (h : Ids C) (T : Transport G k l d s w e)
def Vertices.reindex (F : RelFun C D) : Hom (discrete C.Obj) (discrete D.Obj) :=
  ⟨fun x => F.obj x,fun _ _ _ => rfl⟩

def Vertices.Transport.reindex :
    Transport (F.follow G) h l d (s ∘ F.obj) (fun x => w (F.obj x)) (fun x => e (F.obj x)) where
  H := (cyl (CSS.induced F)).comp T.H
  initial := (congrArg (fun p => (CSS.induced F).comp p) T.initial).trans (CSS.compose F G).symm
  tracks := by
    change (cyl ((includeObj h).comp (CSS.induced F))).comp T.H = _
    rw [Vertices.natural F h k]
    exact congrArg (fun p => (cyl (Vertices.reindex F)).comp p) T.tracks

theorem Vertices.Transport.reindex_sent :
    (T.reindex F h).sent = (CSS.induced F).comp T.sent := rfl

theorem Vertices.Transport.reindex_action (x y : C.Obj) :
    (T.reindex F h).action x y = (MG.action F h k x y).comp (T.action (F.obj x) (F.obj y)) :=
  Hom.ext fun _ => Subtype.ext rfl

end
end WeakUnits.Rezk.Kan.MG
