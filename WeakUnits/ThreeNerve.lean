module
public import WeakUnits.MonoidalNerve
public import WeakUnits.AxisNerve

@[expose] public section

/-! # The Θ₂ and Θ₃ nerves of strict word algebras -/
namespace WeakUnits.Rewriting
open Interval Theta
variable {E : Type}

namespace Strict3
variable (M : Strict3 E) {n : Nat}

noncomputable def bySide (p q : Chain M.direct n) :=
  (M.grouped .horizontal).mul p q

theorem bySide_part (p q : Chain M.direct n) (i j a b) :
    (M.bySide p q).part i j a b = M.high.tensor (p.part i j a b) (q.part i j a b) :=
  (M.grouped .horizontal).part (p := p) (q := q) rfl _ _ _ _

theorem bySide_total (p q : Chain M.direct n) :
    (M.bySide p q).total = M.high.tensor p.total q.total := M.bySide_part _ _ _ _ _ _

theorem bySide_interchange {p q r s : Chain M.direct n}
    (h : M.high.dst p.total = M.high.src q.total)
    (k : M.high.dst r.total = M.high.src s.total) :
    M.bySide ((M.grouped .vertical).mul p q) ((M.grouped .vertical).mul r s) =
      (M.grouped .vertical).mul (M.bySide p r) (M.bySide q s) := by
  have u : M.high.dst (M.bySide p r).total = M.high.src (M.bySide q s).total := by
    rw [bySide_total,bySide_total,M.high.dst_tensor,h,k,M.high.src_tensor]
  let T := M.grouped .vertical
  apply Chain.ext
  intro i j a b
  rw [bySide_part,T.part (p := p) (q := q) h,T.part (p := r) (q := s) k,
    T.part (p := M.bySide p r) (q := M.bySide q s) u,bySide_part,bySide_part]
  exact M.high.interchange (T.pair (p := p) (q := q) h _ _ _ _) (T.pair (p := r) (q := s) k _ _ _ _)

theorem bySide_assoc (p q r : Chain M.direct n) :
    M.bySide (M.bySide p q) r = M.bySide p (M.bySide q r) := by
  apply Chain.ext
  intro i j a b
  rw [bySide_part,bySide_part,bySide_part,bySide_part,M.high.horizontal]

noncomputable def monoidal : Enriched.Monoidal M.inside where
  paths := (Collapse.thetaClosed 2).connected
  one := []
  obj := List.append
  arr := M.bySide
  src p q := (congrArg M.high.src (M.bySide_total p q)).trans (M.high.src_tensor _ _)
  dst p q := (congrArg M.high.dst (M.bySide_total p q)).trans (M.high.dst_tensor _ _)
  unit _ _ := Chain.ext fun i j a b => (M.bySide_part _ _ i j a b).trans (M.high.tensor_id _ _)
  natural := fun f p q => (M.grouped .horizontal).enriched.mul_res f p q rfl
  mul := M.bySide_interchange
  unleft := List.nil_append
  unright := List.append_nil
  unassoc := List.append_assoc
  left _ := Chain.ext fun i j a b => (M.bySide_part _ _ i j a b).trans (M.high.start _)
  right _ := Chain.ext fun i j a b => (M.bySide_part _ _ i j a b).trans (M.high.stop _)
  assoc := M.bySide_assoc

noncomputable def outside := M.monoidal.outside
noncomputable def nerve : Site.SetPre (theta 3) := M.outside.nerve

end Strict3

noncomputable def Algebra.nerve (M : Algebra E) : Site.SetPre (theta 2) := M.plane.nerve

variable {P : Rules}
noncomputable def planeNerve (P : Rules) := (free P).nerve
noncomputable def spatialNerve (Z : Three P) := (strict Z).nerve

end WeakUnits.Rewriting
