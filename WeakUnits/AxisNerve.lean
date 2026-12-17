module
public import WeakUnits.StrictThree
public import WeakUnits.Stack

@[expose] public section

/-! # Interchange on top strings in two and three dimensions -/
namespace WeakUnits.Rewriting
open Interval Theta
variable {E : Type}

namespace Algebra
variable (M : Algebra E)

def vertical : Category M.hom :=
  ⟨List E,M.src,M.dst,M.id,M.seq,M.src_id,M.dst_id,M.src_seq,M.dst_seq,M.left,M.right,M.assoc⟩

def row : Category M.hom :=
  ⟨Unit,fun _ => (),fun _ => (),fun _ => M.id [],M.tensor,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,M.start,M.stop,fun _ _ => M.horizontal _ _ _⟩

theorem stack : Stack M.vertical M.row where
  left _ := ⟨rfl,rfl⟩
  right _ := ⟨rfl,rfl⟩
  point _ := M.vertical.idle_unit _
  diag := by
    intro a b u v _
    change a = M.id (M.src a) at u
    change b = M.id (M.src b) at v
    change M.vertical.Idle (M.tensor a b)
    rw [u,v,M.tensor_id]
    exact M.vertical.idle_unit _
  join := by
    rintro x y _ a b _ ⟨g,rfl⟩ ⟨h,rfl⟩ _
    change M.dst x = M.src y at g
    change M.dst a = M.src b at h
    exact ⟨(M.dst_tensor x a).trans (by rw [g,h]; exact (M.src_tensor _ _).symm),(M.interchange g h).symm⟩

noncomputable def plane := M.stack.enriched

end Algebra

namespace Strict3
variable (M : Strict3 E)
def direct : Category M.high.hom :=
  ⟨M.low.hom,M.s.app,M.t.app,M.e.app,M.top,M.se,M.te,M.source,M.target,M.left,M.right,M.assoc⟩

def layer : Axis → Category M.high.hom
  | .horizontal => M.high.row
  | .vertical => M.high.vertical

theorem fit_layer {a b} {d : Axis} : (M.layer d).dst a = (M.layer d).src b ↔
    M.high.fits d a b := by
  cases d
  · exact ⟨fun _ e => (nomatch e),fun _ => rfl⟩
  exact ⟨fun h _ => h,fun h => h rfl⟩

theorem prod_layer (d : Axis) (a b) : (M.layer d).mul a b = M.high.prod d a b := by
  cases d <;> rfl

theorem edge_left {x y z} (h : M.direct.Seq x y z) :
    M.high.src z = M.high.src x ∧ M.high.dst z = M.high.dst x :=
  h.2 ▸ And.intro (M.src_top h.1) (M.dst_top h.1)

theorem edge_right {x y z} (h : M.direct.Seq x y z) :
    M.high.src z = M.high.src y ∧ M.high.dst z = M.high.dst y :=
  ⟨(M.s.src z).symm.trans ((congrArg _ h.src).trans ((M.s.src x).trans
    ((M.t.src x).symm.trans ((congrArg _ h.1).trans (M.s.src y))))),
    (M.t.dst z).symm.trans ((congrArg _ h.dst).trans (M.t.dst y))⟩

theorem grouped (d : Axis) : Stack M.direct (M.layer d) where
  left := by
    intro x y z e
    cases d
    · exact ⟨rfl,rfl⟩
    exact M.edge_left e
  right := by
    intro x y z e
    cases d
    · exact ⟨rfl,rfl⟩
    exact M.edge_right e
  point := by
    intro o
    cases d with
    | horizontal =>
      change M.direct.Idle (M.high.id [])
      rw [← M.e.unit]
      exact M.direct.idle_unit _
    | vertical =>
      change List E at o
      change M.direct.Idle (M.high.id o)
      rw [← M.e.unit]
      exact M.direct.idle_unit _
  diag := by
    intro x y h k g
    change x = M.e.app (M.s.app x) at h
    change y = M.e.app (M.s.app y) at k
    have t : M.low.fits d (M.s.app x) (M.s.app y) := by
      intro e
      rw [M.s.dst,M.s.src]
      exact M.fit_layer.mp g e
    rw [M.prod_layer,h,k,← M.e.prod d t]
    exact M.direct.idle_unit _
  join := by
    rintro x y _ a b _ ⟨p,rfl⟩ ⟨q,rfl⟩ u
    change M.t.app x = M.s.app y at p
    change M.t.app a = M.s.app b at q
    have g := M.fit_layer.mp u
    have h : M.high.fits d y b := by
      intro e
      rw [← M.s.dst,← M.s.src,← p,← q,M.t.dst,M.t.src]
      exact g e
    simp only [M.prod_layer]
    exact ⟨(M.t.prod _ g).trans (by rw [p,q]; exact (M.s.prod _ h).symm),(M.interchange d g p q).symm⟩

noncomputable def inside := (M.grouped .vertical).enriched

end Strict3
end WeakUnits.Rewriting
