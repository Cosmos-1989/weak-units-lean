module
public import WeakUnits.ColumnEnrichment

@[expose] public section

/-! # Functoriality and detection of strict functors on column nerves -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
variable (P : Tests V n) {A B C : Enriched V}

def onColumns (F : Functor A B) :
    NatMap (Arrow.total (P.family A)) (Arrow.total (P.family B)) where
  app a := P.col B (F.map a.val)
  natural u a := congrArg (P.col B) (F.pre_map (P.on u) a.val).symm

def send (F : Functor A B) : Interval.Enriched.Functor (P.columns A) (P.columns B) where
  obj := F.obj
  hom := P.onColumns F
  src _ := rfl
  dst _ := rfl
  unit a := congrArg (P.col B) (F.unit _ a)
  mul := by
    rintro x ⟨a,b,f⟩ ⟨b',c,g⟩ h
    change b = b' at h; cases h
    exact (congrArg (P.onColumns F).app (P.combine_col A f g)).trans
      ((congrArg (P.col B) (F.comp f g)).trans (P.combine_col B _ _).symm)

theorem send_one (A : Enriched V) : P.send (Functor.id A) = .id _ :=
  Interval.Enriched.Functor.ext (fun _ => rfl) fun s => congrArg (P.col A) (V.right s.val)

theorem send_seq (F : Functor A B) (G : Functor B C) :
    P.send (F.seq G) = (P.send F).seq (P.send G) :=
  Interval.Enriched.Functor.ext (fun _ => rfl) fun s =>
    congrArg (P.col C) (V.assoc s.val (F.hom _ _) (G.hom _ _)).symm

theorem send_faithful (d : P.Dense) {F G : Functor A B} (h : P.send F = P.send G) :
    F = G := by
  have o : F.obj = G.obj := congrArg Interval.Enriched.Functor.obj h
  cases F with | mk u f hf kf =>
    cases G with | mk v g hg kg =>
      change u = v at o
      cases o
      suffices f = g by cases this; rfl
      refine funext fun a => funext fun b => d.probe ?_
      intro x s
      have e := congrArg (fun H : Interval.Enriched.Functor (P.columns A) (P.columns B) =>
        H.hom.app (P.col A s)) h
      exact Arrow.inj (F := P.family B) (a := u a) (b := u b) e

theorem nerve_faithful (d : P.Dense) {F G : Functor A B}
    (h : (P.send F).nerve = (P.send G).nerve) : F = G :=
  P.send_faithful d (Interval.Enriched.Functor.faithful h)

theorem nerve_id {t} (s : (P.columns A).nerve.obj t) :
    (P.send (Functor.id A)).nerve.app s = s := by
  rw [send_one]; rfl

theorem nerve_comp (F : Functor A B) (G : Functor B C)
    {t} (s : (P.columns A).nerve.obj t) :
    (P.send (F.seq G)).nerve.app s = (P.send G).nerve.app ((P.send F).nerve.app s) := by
  rw [send_seq]; rfl

end Tests
end
end WeakUnits.StrictTower
