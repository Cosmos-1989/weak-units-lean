module
public import WeakUnits.SlotOrigin

@[expose] public section

/-! # Recovering a nonempty chain of proper ideals over the origin -/
namespace WeakUnits.Join.Slots.Origin
open CutMaps Cutting Orders Diagram.Pt
variable {B I : Thin} {E : Type} {S : Slots E B} (o : S.Origin) (R : E → E → Prop)

theorem recover (ev : Listed E) (f : (S.fibre R o.point).Obj)
    (h : f ≠ (S.diagram R).zero o.point) :
    ∃ a, (S.start R o.point).app a = f := by
  classical
  let F : Levels R (S.occ o.point o.index) := f o.index
  have good (p : E → Bool) (m : F.has p) : ProperIdeal R p := by
    obtain ⟨⟨x,_,u⟩,⟨y,_,v⟩⟩ := F.across m
    exact ⟨fun x y => F.ideal m _ _ (o.full x),⟨x,u⟩,⟨y,v⟩⟩
  have nonempty : ∃ p, F.has p := by
    apply Classical.byContradiction
    intro k
    apply h
    funext j
    rw [o.sole j]
    exact Levels.ext fun p => ⟨fun e => (k ⟨p,e⟩).elim,fun e => False.elim e⟩
  obtain ⟨p,m⟩ := nonempty
  have sub : Listed (Subdivision.ideals R).Obj :=
    ev.bits.embed (fun p => p.val) (fun _ _ => Subtype.ext)
  obtain ⟨l,t⟩ := sub
  let a : Face (Subdivision.ideals R) := {
    has p := F.has p.val
    nonempty := ⟨⟨p,good p m⟩,m⟩
    finite := ⟨l.filter (fun x => decide (F.has x.val)),fun x => by simp [t x]⟩
    chain := fun m n => F.chain m n }
  refine ⟨a,?_⟩
  funext j
  rw [o.sole j]
  apply Levels.ext
  intro p
  exact (o.onto_start R a o.index p).trans
    ⟨fun ⟨_,v⟩ => v,fun v => ⟨good _ v,v⟩⟩

variable (F : OrderIso I B.rest)

noncomputable def place (o : S.Origin) (R : E → E → Prop) (F : OrderIso I B.rest) :
    ((S.along F).diagram R).groth.Obj → (Family.bundle S R).Obj
  | ⟨root f,_⟩ => ⟨o.point,(S.start R o.point).app f⟩
  | ⟨slot i g,_⟩ => ⟨(F.to i).val,g⟩
  | ⟨cap _,e⟩ => False.elim e

theorem reflects (x y : ((S.along F).diagram R).groth.Obj) :
    ((S.along F).diagram R).groth.le x y ↔
      (Family.bundle S R).le (o.place R F x) (o.place R F y) := by
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  cases x <;> cases y <;> first | exact False.elim u | exact False.elim v | skip
  · rename_i f g
    constructor
    · intro k
      refine ⟨B.refl _,?_⟩
      change (S.fibre R o.point).le
        (((S.diagram R).up (B.refl _)).app ((S.start R o.point).app f)) _
      erw [(S.diagram R).unit]
      exact (o.start_iff R f g).mpr k
    rintro ⟨e,k⟩
    change (S.fibre R o.point).le (((S.diagram R).up e).app ((S.start R o.point).app f)) _ at k
    erw [(S.diagram R).unit] at k
    exact (o.start_iff R f g).mp k
  · rename_i f i g
    constructor
    · intro k
      refine ⟨o.first _,?_⟩
      change (S.fibre R _).le
        (((S.diagram R).up (o.first (F.to i).val)).app (((S.diagram R).atBase _).app f)) g
      erw [(S.diagram R).comp]
      exact k
    rintro ⟨e,k⟩
    change (S.fibre R (F.to i).val).le
      (((S.diagram R).up e).app (((S.diagram R).atBase o.point).app f)) g at k
    erw [(S.diagram R).comp] at k
    exact k
  · rename_i i _ _
    exact ⟨fun h => False.elim h,fun ⟨e,_⟩ => Thin.different o.first (F.to i).property e⟩
  rename_i i _ j _
  exact ⟨fun ⟨e,h⟩ => ⟨(F.reflect i j).mp e,h⟩,fun ⟨e,h⟩ => ⟨(F.reflect i j).mpr e,h⟩⟩

end WeakUnits.Join.Slots.Origin
