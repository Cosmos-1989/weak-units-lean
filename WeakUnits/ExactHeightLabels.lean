module
public import WeakUnits.HeightTotal

@[expose] public section

/-! # Labels on a nerve with no top cells are determined by all the old shapes -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
variable {n k : Nat}
variable {x y z : Shapes n} {X Y : SetPre (siteCat n)}
    {A B D : Part X} {T : Pre (siteCat (n+1))}

namespace Slice
variable {Z : SetPre (siteCat (n+1))} (s : Slice X Z)
    (j : EmptyEnd X) (k : EmptyEnd Z) (h : Z.obj (peak (n+1)) → False)

def domains (j : EmptyEnd X) (k : EmptyEnd Z) (h : Z.obj (peak (n+1)) → False)
    (T : Pre (siteCat (n+1))) : Domains X (Lower.restrict T) Z T :=
  (one X j T).seq (change (s.identify k h) T)

theorem domain_iff (x : Shapes n) (t : X.obj (some x)) :
    ((s.domains j k h T).part A).has (s.atShape x t) ↔ A.has t :=
  (takesImage (s.identify k h) (raise A) (Value.tag x t)).symm

theorem labels_match (p : (space (full X) (Lower.restrict T)).obj 0)
    (q : (space (full Z) T).obj 0)
    (w : ∀ x t, Label.val q (s.atShape x t) trivial = Label.val p t trivial) :
    (s.domains j k h T).total.to.app p = q := by
  apply Domains.to_total
  intro c t u
  obtain ⟨x,rfl⟩ := from_below k h t
  obtain ⟨t,rfl⟩ := s.surjective x t
  let m := s.identify k h
  let l := ((one X j T).compare (full X)).to.app p
  exact (Label.congr l (SetIso.Takes.reverse (takesImage m (raise (full X))) (s.atShape x t) |>.mp u)
    (s := m.inv.app (s.atShape x t)) (t := Value.tag x t) trivial
    (m.left (Value.tag x t))).trans (w x t).symm

end Slice

end
end WeakUnits.Theta.Positive.PureSite.Extension
