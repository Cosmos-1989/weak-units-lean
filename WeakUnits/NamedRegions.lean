module
public import WeakUnits.Simultaneous

@[expose] public section

/-! # The contracted wire graph of prescribed supports -/
namespace WeakUnits.Rewriting
open Orders Line
namespace NamedRegions
variable {P : Rules} {A : Signature P.Edge} {D : Board P} {F : Fill A P.sig}
    {S : A.Box → D.Event → Prop} {c : D.Event → Option A.Box}
/-- The supports are supplied separately. They need not be disjoint. -/
def Disjoint (S : A.Box → D.Event → Prop) :=
  ∀ ⦃i j e⦄, S i e → S j e → i = j

def Names (S : A.Box → D.Event → Prop) (c : D.Event → Option A.Box) :=
  ∀ e i, c e = some i ↔ S i e

def Realizes (S : A.Box → D.Event → Prop) (F : Fill A P.sig) (s : Context P A) :=
  ∃ c, s.Placed F D c ∧ Names S c

noncomputable def mark (S : A.Box → D.Event → Prop) (e : D.Event) : Option A.Box := by
  classical
  exact if h : ∃ i, S i e then some h.choose else none

theorem Names.disjoint (u : Names S c) : Disjoint S :=
  fun _ _ e h k => Option.some.inj (((u e _).mpr h).symm.trans ((u e _).mpr k))

theorem Disjoint.names (u : Disjoint S) : Names S (mark S) := by
  intro e i
  unfold mark
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun r => r ▸ h.choose_spec,fun t => u h.choose_spec t⟩
  rename_i h
  exact ⟨fun t => by contradiction,fun t => False.elim (h ⟨i,t⟩)⟩

theorem Names.unique (u : Names S c) : c = mark S := by
  have k := u.disjoint.names
  funext e
  cases h : c e with
  | some i => exact ((k e i).mpr ((u e i).mp h)).symm
  | none =>
    cases r : mark S e with
    | none => rfl
    | some i => exact h.symm.trans ((u e i).mpr ((k e i).mp r))

/-- One vertex for each named support and one for each remaining box. -/
abbrev Vertex (S : A.Box → D.Event → Prop) :=
  Board.Index (A := A) (D := D) (mark S)

noncomputable def owner (S : A.Box → D.Event → Prop) : D.Event → Vertex S :=
  Panel.owner (A := A) (D := D) (mark S)

def Edge (S : A.Box → D.Event → Prop) (i j : Vertex S) : Prop :=
  i ≠ j ∧ ∃ x y, owner S x = i ∧ owner S y = j ∧ Planar.sliceWire (slice D.tile D.order) x y

theorem owner_iff (h : Disjoint S) (i : A.Box) (e : D.Event) :
    owner S e = .inl i ↔ S i e := by
  rw [← h.names e i]
  unfold owner Panel.owner
  split <;> simp_all

theorem Realizes.unique (f : F.Complete) {s t : Context P A}
    (a : Realizes S F s) (b : Realizes S F t) : s = t := by
  obtain ⟨_,h,u⟩ := a
  obtain ⟨_,k,v⟩ := b
  rw [u.unique] at h
  rw [v.unique] at k
  exact h.unique_context k f

end NamedRegions
end WeakUnits.Rewriting
