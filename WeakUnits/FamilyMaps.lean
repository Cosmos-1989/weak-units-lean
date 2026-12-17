module
public import WeakUnits.FramedFactors

@[expose] public section

/-! # Top strings and their families of active ordinal maps

The bases may include the trivial base. All slots are retained, so an
empty source string cannot cover a nonempty target string.
-/
namespace WeakUnits.Cutting
open CutMaps Join Words Pasting
variable {B : Thin} {X G C : Type} {R : X → X → Prop} {M : Model G C}
    {S : Slots X B}

structure Family (S : Slots X B) (M : Model G C) (R : X → X → Prop) where
  layer : ∀ i, Layout M R (S.J i) (S.occ i)
  top : Top M

namespace Family
variable (L : Family S M R)

abbrev Entry (i) := (L.layer i).Objects L.top
abbrev Obj := Σ i, L.Entry i

noncomputable def code (p : L.Obj) := (L.layer p.1).encode L.top p.2
noncomputable def value (i) (u : (S.fibre R i).Obj) : L.Obj :=
  ⟨i,(L.layer i).decode L.top u⟩

noncomputable def scale (p : L.Obj) (j) :
    Scale (L.code p j) (p.2.val j).length := (L.layer p.1).scale L.top p.2 j

structure Maps (p q : L.Obj) (e : B.le p.1 q.1) where
  app : ∀ j, Arrow (p.2.val (S.parent e j)).length (q.2.val j).length
  tracks : ∀ j, Scale.Tracks (L.scale p (S.parent e j)) (L.scale q j) (app j)

variable {L} {p q : L.Obj} {e : B.le p.1 q.1}

theorem Maps.unique (u v : L.Maps p q e) : u = v := by
  have eq := funext fun j => (u.tracks j).unique (v.tracks j)
  cases u
  cases v
  cases eq
  rfl

theorem Maps.active (u : L.Maps p q e) (j) : Theta.Support.Ordinal.Active (u.app j) :=
  (u.tracks j).active (S.incl e j)

theorem Maps.stationary (u : L.Maps p q e) (j)
    (nil : p.2.val (S.parent e j) = []) : q.2.val j = [] := by
  obtain ⟨a,b⟩ := u.active j
  let f := u.app j
  have h : f.last = f.first := by
    have len : (p.2.val (S.parent e j)).length = 0 := by rw [nil]; rfl
    exact (show ∀ i k hi hk, i = k → f.atV i hi = f.atV k hk from by
      rintro _ _ _ _ rfl; rfl) _ _ _ _ len
  exact List.length_eq_zero_iff.mp (b.symm.trans (h.trans a))

theorem maps_iff :
    Nonempty (L.Maps p q e) ↔
      (S.fibre R q.1).le ((S.refineMap R e).app (L.code p)) (L.code q) := by
  constructor
  · rintro ⟨u⟩ j
    exact (u.tracks j).restrict (S.incl e j)
  intro h
  have z := fun j => (Scale.ordinal (L.scale p (S.parent e j)) (L.scale q j)
    (S.incl e j)).mp (h j)
  exact ⟨⟨fun j => (z j).choose,fun j => (z j).choose_spec.2.1⟩⟩

variable (L)

def source : Thin where
  Obj := L.Obj
  le p q := ∃ e, Nonempty (L.Maps p q e)
  refl p := by
    refine ⟨B.refl p.1,maps_iff.mpr ?_⟩
    change (S.fibre R p.1).le (((S.diagram R).up _).app _) _
    rw (config := {transparency := .default}) [(S.diagram R).unit]
    exact (S.fibre R p.1).refl _
  trans := by
    rintro p q t ⟨e,h⟩ ⟨d,g⟩
    refine ⟨B.trans e d,maps_iff.mpr ?_⟩
    have r := ((S.diagram R).up d).mono (maps_iff.mp h)
    change (S.fibre R t.1).le (((S.diagram R).up d).app
      (((S.diagram R).up e).app (L.code p))) _ at r
    rw (config := {transparency := .default}) [(S.diagram R).mul] at r
    exact (S.fibre R t.1).trans r (maps_iff.mp g)

def bundle (S : Slots X B) (R : X → X → Prop) : Thin where
  Obj := Σ i, (S.fibre R i).Obj
  le p q := ∃ e : B.le p.1 q.1, (S.fibre R q.1).le (((S.diagram R).up e).app p.2) q.2
  refl p := by
    refine ⟨B.refl _,?_⟩
    rw (config := {transparency := .default}) [(S.diagram R).unit]
    exact (S.fibre R _).refl _
  trans := by
    rintro p q t ⟨e,h⟩ ⟨d,g⟩
    have r := ((S.diagram R).up d).mono h
    rw (config := {transparency := .default}) [(S.diagram R).mul] at r
    exact ⟨_,(S.fibre R _).trans r g⟩

noncomputable def forward : Map L.source (bundle S R) where
  app p := ⟨p.1,L.code p⟩
  mono := by rintro _ _ ⟨e,h⟩; exact ⟨e,maps_iff.mp h⟩

noncomputable def backward : Map (bundle S R) L.source where
  app p := L.value p.1 p.2
  mono := by
    rintro ⟨i,u⟩ ⟨j,v⟩ ⟨e,h⟩
    refine ⟨e,maps_iff.mpr ?_⟩
    dsimp only [code,value]
    rw (config := {transparency := .default}) [Layout.encode_decode,Layout.encode_decode]
    exact h

theorem inverse_left (p : L.source.Obj) : L.backward.app (L.forward.app p) = p := by
  rcases p with ⟨i,u⟩
  exact congrArg (Sigma.mk i) ((L.layer i).decode_encode L.top u)

theorem inverse_right (p : (bundle S R).Obj) : L.forward.app (L.backward.app p) = p := by
  rcases p with ⟨i,u⟩
  exact congrArg (Sigma.mk i) ((L.layer i).encode_decode L.top u)

end Family
end WeakUnits.Cutting
