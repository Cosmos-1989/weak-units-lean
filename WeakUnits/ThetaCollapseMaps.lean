module
public import WeakUnits.ThetaCollapseCells

@[expose] public section

/-!
# Nondegenerate maps of shapes

In Θₙ every nondegenerate map into a representable is monic and reflects
activity under precomposition. Thus transition maps between nondegenerate
presentations preserve the distinction between proper parts and their
complements. The induction uses jointly nondegenerate families because
one source slot can traverse several target slots.
-/

namespace WeakUnits.Theta.Collapse
open Site
variable {C : Cat} {S : Support C} {x y z : C.Obj} {I : Type} {Y : I → C.Obj}

/-- No nontrivial endomorphism fixes every member of the family. -/
def Free (p : ∀ i, C.hom x (Y i)) : Prop :=
  ∀ t : C.hom x x, (∀ i, C.mul t (p i) = p i) → t = C.unit x

structure Maps (S : Support C) : Prop where
  mono : ∀ {I : Type} {x z : C.Obj} {Y : I → C.Obj} {p : ∀ i, C.hom x (Y i)},
    Free p → ∀ f g : C.hom z x, (∀ i, C.mul f (p i) = C.mul g (p i)) → f = g
  active : ∀ {I : Type} {x z : C.Obj} {Y : I → C.Obj} {p : ∀ i, C.hom x (Y i)},
    Free p → ∀ f : C.hom z x, (∀ i, S.active (C.mul f (p i))) → S.active f

namespace Wreath
open WeakUnits.Pasting Support.Wreath
variable {X Z : Shape C} {B : I → Shape C} {p : ∀ i, Hom X (B i)} (H : Collapse C S)
    (K : Maps S) (u : Free (C := wreath C) p)

/-- A lower column of a family, indexed by all slots it crosses. -/
abbrev Hits (p : ∀ i, Hom X (B i)) (j : Fin X.len) :=
  Σ i : I, {k : Fin (B i).len // Cross (p i).outer j k}

def column (p : ∀ i, Hom X (B i)) (j : Fin X.len) (a : Hits p j) :
    C.hom (X.slot j) ((B a.1).slot a.2.val) :=
  (p a.1).inner j a.2.val a.2.property

include u in
theorem free_col (j : Fin X.len) : Free (column p j) := by
  intro t h
  apply Classical.byContradiction
  intro ne
  obtain ⟨r,nr,k⟩ := change_one (X := X) (i := j) ne
  apply nr
  apply u r
  intro i
  exact k (p i) (fun l b => h ⟨i,l,b⟩)

include H u in
theorem joint_le {a b} {ha : a ≤ X.len} {hb : b ≤ X.len}
    (e : ∀ i, (p i).outer.atV a ha ≤ (p i).outer.atV b hb) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro lt
  have small : b < X.len := Nat.lt_of_lt_of_le lt ha
  obtain ⟨r,nr,k⟩ := erase_fixed H (X := X) ⟨b,small⟩
  apply nr
  apply u r
  intro i
  apply k
  exact Nat.le_antisymm ((p i).outer.mono _ _ _ _ (Nat.le_succ b))
    (Nat.le_trans ((p i).outer.mono _ _ _ _ lt) (e i))

include H K u in
theorem family_mono (f g : Hom Z X) (e : ∀ i, mul f (p i) = mul g (p i)) : f = g := by
  refine Hom.ext (Arrow.ext ?_) ?_
  · intro l h
    have eq (i : I) : (p i).outer.atV _ (f.outer.bound l h) =
        (p i).outer.atV _ (g.outer.bound l h) :=
      congrArg (fun q => q.outer.atV l h) (e i)
    exact Nat.le_antisymm (joint_le H u fun i => Nat.le_of_eq (eq i))
      (joint_le H u fun i => Nat.le_of_eq (eq i).symm)
  · intro l j a b
    apply K.mono (free_col u j)
    rintro ⟨i,k,c⟩
    exact (component f (p i) _ _ _ a c (compose_cross a c)).symm.trans
      ((inner_eq (e i) _ _ (compose_cross a c) (compose_cross b c)).trans
        (component g (p i) _ _ _ b c (compose_cross b c)))

include H K u in
theorem family_active (f : Hom Z X) (e : ∀ i, Active S (mul f (p i))) :
    Active S f := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply Nat.eq_zero_of_le_zero
    apply joint_le H u (hb := Nat.zero_le X.len) (ha := f.outer.bound 0 (Nat.zero_le _))
    intro i
    exact Nat.le_trans (Nat.le_of_eq (e i).1.1) (Nat.zero_le _)
  · apply Nat.le_antisymm f.outer.last_le
    apply joint_le H u (ha := Nat.le_refl _) (hb := f.outer.last_le)
    intro i
    exact Nat.le_trans ((p i).outer.bound _ _) (Nat.le_of_eq (e i).1.2.symm)
  · intro l j a
    apply K.active (free_col u j)
    rintro ⟨i,k,c⟩
    have act := (e i).2 _ _ (compose_cross a c)
    erw [component f (p i) l j k a c (compose_cross a c)] at act
    exact act

end Wreath

theorem wreathMaps (H : Collapse C S) (K : Maps S) : Maps (Support.wreathSystem S) where
  mono hp f g e := Wreath.family_mono H K hp f g e
  active hp f e := Wreath.family_active H K hp f e

theorem thetaMaps (n : Nat) : Maps (Support.thetaSystem n) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ => rfl,fun _ _ _ => trivial⟩
  | succ n ih => exact wreathMaps (thetaClosed n) ih

variable (H : Collapse C S) (K : Maps S)

include H in
theorem single {p : C.hom x y} (h : Nondegenerate S (yo y) p) :
    Free (C := C) (Y := fun _ : Unit => y) (fun _ => p) :=
  fun _ e => H.stabilizer h (e ())

include H K in
theorem mono {p : C.hom x y} (h : Nondegenerate S (yo y) p)
    {f g : C.hom z x} (e : C.mul f p = C.mul g p) : f = g :=
  K.mono (single H h) _ _ (fun _ => e)

include H K in
theorem reflect_active {p : C.hom x y} (h : Nondegenerate S (yo y) p)
    (f : C.hom z x) (e : S.active (C.mul f p)) : S.active f :=
  K.active (single H h) _ (fun _ => e)

/-- The map into any presentation of a nondegenerate label is nondegenerate. -/
theorem factor_nd {X : SetPre C} {a : X.obj x} {b : X.obj y} (h : Nondegenerate S X a)
    {p : C.hom x y} (e : X.res p b = a) : Nondegenerate S (yo y) p := by
  intro w q hq r eq
  change C.hom w y at r
  change C.mul q r = p at eq
  apply h q hq (X.res r b)
  rw [X.comp,eq,e]

include H K in
/-- Active transition maps between nondegenerate presentations pull
the union of proper parts back to the union of proper parts. -/
theorem transition {X : SetPre C} {a : X.obj x} {b : X.obj y} (h : Nondegenerate S X a)
    {p : C.hom x y} (e : X.res p b = a) (hp : S.active p) (f : C.hom z x) :
    (S.proper y).has (C.mul f p) ↔ (S.proper x).has f := by
  rw [S.proper_iff,S.proper_iff]
  exact not_congr ⟨reflect_active H K (factor_nd h e) f,fun k => S.active_mul k hp⟩

end WeakUnits.Theta.Collapse
