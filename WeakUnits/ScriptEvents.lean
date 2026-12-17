module
public import WeakUnits.ProductRecovery
public import WeakUnits.SumSchedule
public import WeakUnits.TopInterchange

@[expose] public section

/-! # Arbitrary occurrence names for the factors of a three-arrow -/
namespace WeakUnits.Rewriting
open Words Orders Histories Cutting
variable {P : Rules} {Z : Three P} {I J : Type} {a b c f : Cell3 Z} {d : Axis}
namespace Marked
variable {s t : Script Z I} {u v : Script Z J}

theorem Realizes.presents (h : Realizes s a) (l) : a.Presents l ↔ Exchange3 (plain s) l := by
  obtain ⟨p,rfl,e⟩ := h.rep
  rw [Cell3.presents_iff,e]

theorem WeaveAppend {x y z w : Cell P} {p q : Script Z (I ⊕ J)}
    (r : Weave d x y s u p) (l : Run3 x (plain s) z) (k : Run3 y (plain u) w)
    (g : Weave d z w t v q) : Weave d x y (s ++ t) (u ++ v) (p ++ q) := by
  induction r with
  | nil =>
    obtain rfl := Run3.empty.mp l
    obtain rfl := Run3.empty.mp k
    exact g
  | left i m e _ ih => exact .left i m e (ih (Run3.cons_iff.mp l).2 k)
  | right i m e _ ih => exact .right i m e (ih l (Run3.cons_iff.mp k).2)

variable [DecidableEq I]

def Realizes.events (h : Realizes s a) : Events (model3 Z) a I where
  base := labels s
  nodup := h.enum.1
  all := h.enum.2
  rel := before s
  irr i p := Nat.lt_irrefl _ (p (start s))
  trans _ _ _ e g x := Nat.lt_trans (e x) (g x)
  start := (system h.enum.1).extends_order (start s)
  run w l := ∃ t, Reach s t ∧ plain t = l ∧ labels t = w
  schedule m e := by
    obtain ⟨_,⟨⟨t,r⟩,l,w⟩,_⟩ := ((history_correspondence (system h.enum.1)
      (observations h.enum.1) (start s)).2 _).mp ⟨m,e⟩
    exact ⟨_,_,r,l,w⟩
  valid := by
    intro l
    change a.Presents l ↔ _
    rw [h.presents]
    constructor
    · intro e
      obtain ⟨_,r,t⟩ := lift_exchange e rfl
      exact ⟨_,_,r,t,rfl⟩
    rintro ⟨_,_,r,rfl,_⟩
    exact r.forget
  orders := by
    rintro _ _ ⟨t,r,rfl,rfl⟩
    exact ⟨r.perm,(system h.enum.1).extends_order ⟨_,r⟩⟩
  size := by rintro _ _ ⟨_,_,rfl,rfl⟩; simp [labels,plain]
  named := by
    rintro _ _ _ ⟨_,r,rfl,rfl⟩ ⟨_,g,e,rfl⟩
    exact congrArg labels (forget_unique h.enum.1 r g e.symm)
  actual := by
    rintro _ _ _ ⟨_,r,rfl,rfl⟩ ⟨_,g,rfl,e⟩
    obtain ⟨_,w⟩ := r.symm.trans g
    exact congrArg plain (rigidity w (r.perm.nodup h.enum.1) e.symm)
  lift := by
    rintro _ _ _ _ ⟨_,r,rfl,rfl⟩ g
    obtain ⟨_,_,_,_,_,a,b,m,u,v⟩ := lift_at g
    exact ⟨_,_,_,_,a,b,_,r.trans (.step m),u,v⟩
  exchange := by
    rintro p q i j _ ⟨t,r,rfl,e⟩ l k
    have flip : Flip i j (order (s := s) ⟨t,r⟩) (p ++ j::i::q) :=
      show Flip i j (labels t) _ from e.symm ▸ Flip.after _ _ _ _
    obtain ⟨u,m,z⟩ := (executable_iff (system h.enum.1) flip).mpr ⟨l,k⟩
    exact ⟨_,⟨_,u.property,rfl,z⟩,swap_at (r.perm.nodup h.enum.1) m e z⟩

end Marked
end WeakUnits.Rewriting
