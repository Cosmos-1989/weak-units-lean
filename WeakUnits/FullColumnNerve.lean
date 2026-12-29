module
public import WeakUnits.ColumnRecovery

@[expose] public section

/-! # Full faithfulness of the column nerve for iterated enrichment -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
variable (P : Tests V n) {A B C : Enriched V}

variable (d : P.Dense)

/-- Preservation on the test shapes implies preservation on every parameter object. -/
def recover (H : Interval.Enriched.Functor (P.columns A) (P.columns B)) : Functor A B where
  obj := P.objectMap H
  hom := P.recoveredHom H d
  unit T a := by
    apply d.probe
    intro x u
    rw [← V.assoc, A.pre_id, B.pre_id]
    exact P.column_unit H d a x
  comp f g := by
    apply d.probe
    intro x u
    rw [← V.assoc, A.pre_mul, B.pre_mul, ← V.assoc u f, ← V.assoc u g]
    exact P.column_mul H d _ _

theorem send_recover (H : Interval.Enriched.Functor (P.columns A) (P.columns B)) :
    P.send (P.recover d H) = H := by
  refine Interval.Enriched.Functor.ext (fun _ => rfl) ?_
  rintro x ⟨a,b,f⟩
  exact P.recovered_spec H d f

theorem recover_send (F : Functor A B) : P.recover d (P.send F) = F :=
  P.send_faithful d (P.send_recover d _)

variable (Q : NatMap (P.columns A).nerve (P.columns B).nerve)

def decode : Functor A B := P.recover d (Interval.Enriched.Recover.recover Q)

theorem encode_decode : (P.send (P.decode d Q)).nerve = Q := by
  rw [decode, send_recover, Interval.Enriched.Recover.nerve]

theorem decode_encode (F : Functor A B) : P.decode d (P.send F).nerve = F :=
  P.nerve_faithful d (P.encode_decode d _)

include d in
theorem fully_faithful : ∃ F : Functor A B, (P.send F).nerve = Q ∧
    ∀ G : Functor A B, (P.send G).nerve = Q → G = F :=
  ⟨_,P.encode_decode d Q,fun _ h => P.nerve_faithful d (h.trans (P.encode_decode d Q).symm)⟩

end Tests
end
end WeakUnits.StrictTower
