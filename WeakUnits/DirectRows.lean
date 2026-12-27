module
public import WeakUnits.FoldedTruncation
public import WeakUnits.UnitComponents
public import WeakUnits.KanMonos

@[expose] public section

/-! # Consecutive edges in an ordinary multisimplicial diagram -/

namespace WeakUnits.Theta.Positive.Rect.Direct
open Pasting (Arrow Simp Map HEquiv WeakMap StringDiagram)
open Multi
variable {C : Cat} {x y : C.Obj} {a m n : Nat} {Y : Pre (delta C)}
noncomputable section

open Strings (endpoints)
def row (Y : Pre (delta C)) (a : Nat) : Pre C where
  obj t := Y.obj (a,t)
  act {s t} f := Y.act (x := (a,s)) (y := (a,t)) (Arrow.ident a,f)
  ident {t _} z := Y.ident (x := (a,t)) z
  comp {s t r _} f g z :=
    Y.comp (x := (a,s)) (y := (a,t)) (z := (a,r)) (Arrow.ident a,f) (Arrow.ident a,g) z

def along (Y : Pre (delta C)) (t : C.Obj) (u : Arrow m n) :
    Map (Y.obj (n,t)) (Y.obj (m,t)) := Y.act (u,C.unit t)

def string (Y : Pre (delta C)) (a : Nat) (t : C.Obj) : StringDiagram a where
  points := Y.obj (0,t)
  edge _ := Y.obj (1,t)
  src _ := along Y t (Arrow.pick (⟨0,Nat.zero_lt_succ 1⟩ : Fin 2))
  dst _ := along Y t (Arrow.pick (⟨1,Nat.lt_succ_self 1⟩ : Fin 2))

/-- The equivalence must be the particular map restricting to vertices
and successive edges. -/
def Spines (Y : Pre (delta C)) : Prop :=
  ∀ a t, ∃ f : Map (Y.obj (a,t)) (string Y a t).strings, HEquiv f ∧
    ∀ {n} (z : (Y.obj (a,t)).obj n),
    (∀ i, (f.app z).vertex i = (along Y t (Arrow.pick i)).app z) ∧
    (∀ j, (f.app z).column j =
      (along Y t (endpoints j.val (j.val+1) (Nat.le.step Nat.le.refl) j.isLt)).app z)

open Prolong (read Segal)
open Prolong.Full (rows)
open Unital.Extension.Pin (unitStep)

theorem edge_eq (j : Fin a) :
    endpoints j.val (j.val+1) (Nat.le_succ _) j.isLt = (unitStep j).val := by
  apply Arrow.ext
  intro i h
  change (if i = 0 then j.val else j.val+1) =
    (if i = 0 then j.castSucc else j.succ).val
  split <;> rfl

theorem spines_iff : Spines Y ↔ Segal (rows Y) := by
  constructor
  · intro h a t
    obtain ⟨f,v,p⟩ := h a t
    have e : f = read (rows Y) a t := by
      apply Map.ext
      intro n z
      apply StringDiagram.Entry.ext (p z).1
      intro j
      rw [(p z).2 j,edge_eq]
      rfl
    exact e ▸ v
  intro k a t
  refine ⟨read (rows Y) a t,k a t,fun z => ⟨fun _ => rfl,fun j => ?_⟩⟩
  rw [edge_eq]
  rfl

end
end WeakUnits.Theta.Positive.Rect.Direct
