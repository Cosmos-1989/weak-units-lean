module
public import WeakUnits.PlaneOrder
public import WeakUnits.PlaneCells
public import WeakUnits.FactorChains

@[expose] public section

/-! # Factorizations of an actual two-arrow by vertical cuts -/
namespace WeakUnits.Rewriting
open Words Orders

variable {P : Rules} {E : Type} {l k m : History P} {i : Nat}

inductive Pivot : Step P → Step P → Step P → Step P → Prop
  | lr (u v w : Word P) (a b : P.Box) :
      Pivot (NW u v w a b) (SE u v w a b) (NE u v w a b) (SW u v w a b)
  | rl (u v w : Word P) (a b : P.Box) :
      Pivot (NE u v w a b) (SW u v w a b) (NW u v w a b) (SE u v w a b)

theorem Pivot.exchange (h : Adjacent Pivot i l k) : Exchange l k := by
  cases h with
  | swap p q g =>
    cases g with
    | lr => exact .swap p q _ _ _ _ _
    | rl => exact (Exchange.swap p q _ _ _ _ _).symm

theorem Exchange.locked (e : Exchange l k) :
    Locked Pivot [] l k ∧ Locked Pivot [] k l := by
  induction e with
  | refl => exact ⟨.refl _,.refl _⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,jh.2.trans ih.2⟩
  | swap p q u v w a b =>
    exact ⟨.one (.swap p q (.lr u v w a b)) List.not_mem_nil,
      .one (.swap p q (.rl u v w a b)) List.not_mem_nil⟩

def Cell.Presents (a : Cell P) (l : History P) := ∃ p, a = ofPath p ∧ p.steps = l

theorem Cell.presents_iff {p : Path P} : (ofPath p).Presents k ↔ Exchange p.steps k := by
  constructor
  · rintro ⟨q,e,rfl⟩; exact (eq.mp e).2
  · intro h
    exact ⟨⟨_,_,_,h.preserves.mp p.runs⟩,eq.mpr ⟨rfl,h⟩,rfl⟩

def model2 (P : Rules) : Model (Step P) (Cell P) where
  presents := Cell.Presents
  rule := Pivot
  unique := by
    rintro l a b pos ⟨⟨x,y,_,r⟩,rfl,rfl⟩ ⟨⟨x',y',_,f⟩,rfl,e⟩
    dsimp at e
    subst_vars
    cases r with
    | nil => contradiction
    | cons e _ => exact Cell.eq.mpr ⟨e.trans (Run.cons_iff.mp f).1.symm,.refl _⟩
  split := by
    rintro l k a ⟨⟨x,y,t,g⟩,rfl,e⟩
    change t = l ++ k at e
    subst t
    obtain ⟨z,p,q⟩ := g.split
    exact ⟨_,_,⟨⟨_,_,_,p⟩,rfl,rfl⟩,⟨_,_,_,q⟩,rfl,rfl⟩
  changes := by
    rintro a l k i ⟨p,rfl,rfl⟩ h
    exact Cell.presents_iff.mpr (Pivot.exchange h)
  same := by
    rintro a l k ⟨p,rfl,rfl⟩ g
    exact (Cell.presents_iff.mp g).locked.1

variable {d : E → Tile P} {p q r : List E} {x y : Line P.Edge} {a b : E}

theorem Plot.lift_at (h : Plot d x p l y) (e : Adjacent Pivot i l k) :
    ∃ u v a b, p = u ++ a::b::v ∧ i = u.length+1 ∧
      Plot d x (u ++ b::a::v) k y ∧ Route (overlap d) p (u ++ b::a::v) := by
  cases e with
  | swap s t e =>
    obtain ⟨_,u,_,rfl,g,f⟩ := h.split_steps
    cases f with
    | cons l k =>
      cases k with
      | cons r z =>
        cases e with
        | lr =>
          obtain ⟨dis,_,c,e⟩ := l.realize_lr r
          exact ⟨_,_,_,_,rfl,congrArg Nat.succ g.length.symm,g.append (.cons c (.cons e z)),
            .swap _ _ _ _ dis (fun v => dis (Tile.symm v))⟩
        | rl =>
          obtain ⟨dis,_,c,e⟩ := l.realize_rl r
          exact ⟨_,_,_,_,rfl,congrArg Nat.succ g.length.symm,g.append (.cons c (.cons e z)),
            .swap _ _ _ _ dis (fun v => dis (Tile.symm v))⟩

theorem Plot.exchange_at (h : Plot d x (p ++ a::b::q) l y) (ne : ¬ overlap d a b) :
    ∃ k, Plot d x (p ++ b::a::q) k y ∧ Adjacent Pivot (p.length+1) l k := by
  obtain ⟨_,u,_,rfl,g,f⟩ := h.split
  rw [g.length]
  cases f with
  | cons l k =>
    cases k with
    | cons r z =>
      rcases ((d a).apart (d b)).mp ne with t|t
      · obtain ⟨_,_,_,rfl,rfl,_,m,n⟩ := l.lr r t
        exact ⟨_,g.append (.cons m (.cons n z)),.swap u _ (.lr _ _ _ _ _)⟩
      · obtain ⟨_,_,_,rfl,rfl,_,m,n⟩ := l.rl r t
        exact ⟨_,g.append (.cons m (.cons n z)),.swap u _ (.rl _ _ _ _ _)⟩

theorem apart_adjacent (h : Route (overlap d) r (p ++ a::b::q))
    (g : ¬ flow d r a b) : ¬ overlap d a b := by
  rintro ⟨i,u,v⟩
  have f := flow_slice d r i
  rw [slices h,slice_append,slice_hit u,slice_hit v] at f
  exact g ((List.pairwise_cons.mp (List.pairwise_append.mp f).2.1).1 _ List.mem_cons_self)

def planeEvents (p : Path P) (C : Coordinates p.steps) :
    Events (model2 P) (Cell.ofPath p) (Fin p.steps.length) where
  base := List.finRange _
  nodup := List.nodup_finRange _
  all := List.mem_finRange
  rel := C.order
  irr := (flow_order C.tile (List.nodup_finRange _)).1
  trans := (flow_order C.tile (List.nodup_finRange _)).2
  start := ((C.legal _).mp (.refl _)).2
  run w l := C.linear w ∧ Plot C.tile C.input w l C.output
  schedule perm ext := by
    obtain ⟨_,h,_⟩ := C.realizes ⟨perm,ext⟩
    exact ⟨_,⟨perm,ext⟩,h⟩
  valid := by
    intro l
    change (Cell.ofPath p).Presents l ↔ _
    rw [Cell.presents_iff]
    constructor
    · intro t
      obtain ⟨w,k,g,_⟩ := C.intrinsic t
      exact ⟨w,k,g⟩
    rintro ⟨w,k,g⟩
    exact C.plotted.exchange_iff.mpr ⟨_,g,slices ((C.legal _).mpr k)⟩
  orders h := h.1
  size h := h.2.length
  named h g := h.2.rigid g.2
    ((slices ((C.legal _).mpr h.1)).symm.trans (slices ((C.legal _).mpr g.1)))
  actual h g := (h.2.det g.2).1
  lift h e := by
    obtain ⟨_,_,_,_,a,b,g,r⟩ := h.2.lift_at e
    exact ⟨_,_,_,_,a,b,(C.legal _).mp (((C.legal _).mpr h.1).trans r),g⟩
  exchange h ne _ := by
    have r := (C.legal _).mpr h.1
    have dis := apart_adjacent r ne
    obtain ⟨k,g,e⟩ := h.2.exchange_at dis
    exact ⟨_,⟨(C.legal _).mp (r.trans (.swap _ _ _ _ dis
      (fun v => dis (Tile.symm v)))),g⟩,e⟩

end WeakUnits.Rewriting
