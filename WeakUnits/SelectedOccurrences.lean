module
public import WeakUnits.PlaneContext

@[expose] public section

/-!
# A family of selected full occurrences

The boxes outside a selected family need no prescribed compatible
schedules. In a witness for one of the selected occurrences, each such
box lies either before or after that occurrence. This supplies all the
extra pairwise witnesses for the completed partition.
-/
namespace WeakUnits.Rewriting
open Orders Line
variable {P : Rules} {E B : Type} {d : E → Tile P} {p : List E}
    {x y : Line P.Edge} {l : History P}

theorem Block.together_atom {a : Block d} (h : a.occurs p) (e : E)
    (m : e ∈ p) (out : e ∉ a.code) : Together p a (atom d e) := by
  obtain ⟨u,v,t⟩ := h
  have k := t.perm.mem_iff.mp m
  rw [List.mem_append,List.mem_append] at k
  rcases k with (k|k)|k
  · obtain ⟨s,w,rfl⟩ := List.mem_iff_append.mp k
    right
    refine ⟨s,w,v,?_⟩
    simpa [atom] using t
  · contradiction
  obtain ⟨s,w,rfl⟩ := List.mem_iff_append.mp k
  left
  refine ⟨u,s,w,?_⟩
  simpa [atom] using t

theorem Together.symm {a b : Block d} (h : Together p a b) : Together p b a := Or.symm h

theorem atom_occurs (d : E → Tile P) {a : E} (h : a ∈ p) : (Block.atom d a).occurs p := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨l,r,by simp [Block.atom,Route.refl]⟩

theorem Together.disjoint {a b : Block d} (h : Together p a b) (nd : p.Nodup)
    {e : E} (u : e ∈ a.code) (v : e ∈ b.code) : False := by
  have one {a b : Block d} (t : Earlier p a b) (r : e ∈ a.code) (s : e ∈ b.code) : False := by
    obtain ⟨l,m,z,k⟩ := t
    have h := (List.pairwise_append.mp (k.perm.nodup nd)).1
    exact (List.pairwise_append.mp h).2.2 e
      (List.mem_append_left m (List.mem_append_right l r)) e s rfl
  exact h.elim (fun t => one t u v) (fun t => one t v u)

/-- No enumeration of the family is required. Each occurrence uses at
least one box, so disjointness forces finiteness. -/
structure Selected (d : E → Tile P) (p : List E) (B : Type) where
  nodup : p.Nodup
  exhaustive : ∀ a, a ∈ p
  region : B → Block d
  witness : ∀ b, (region b).occurs p
  pairs : ∀ a b, a ≠ b → Together p (region a) (region b)

namespace Selected
variable (F : Selected d p B)

abbrev Rest := {e : E // ∀ b, e ∉ (F.region b).code}
abbrev Slots := B ⊕ F.Rest

def part : F.Slots → Block d
  | .inl b => F.region b
  | .inr e => Block.atom d e.val

theorem occurs (b : F.Slots) : (F.part b).occurs p := by
  cases b with
  | inl a => exact F.witness a
  | inr e => exact atom_occurs _ (F.exhaustive _)

theorem together (a b : F.Slots) (ne : a ≠ b) : Together p (F.part a) (F.part b) := by
  cases a with
  | inl i =>
    cases b with
    | inl j => exact F.pairs i j (fun e => ne (congrArg Sum.inl e))
    | inr e => exact Block.together_atom (F.witness i) e.val (F.exhaustive _) (e.property i)
  | inr e =>
    apply Together.symm
    apply Block.together_atom (F.occurs b) e.val (F.exhaustive _)
    cases b with
    | inl i => exact e.property i
    | inr z =>
      intro u
      have eq : e.val = z.val := List.mem_singleton.mp u
      exact ne (congrArg Sum.inr (Subtype.ext eq))

noncomputable def owner (e : E) : F.Slots := by
  classical
  exact if h : ∃ b, e ∈ (F.region b).code then .inl h.choose
    else .inr ⟨e,fun b t => h ⟨b,t⟩⟩

theorem owns (e : E) (b : F.Slots) : F.owner e = b ↔ e ∈ (F.part b).code := by
  have m : e ∈ (F.part (F.owner e)).code := by
    unfold owner
    split
    · rename_i h
      exact h.choose_spec
    exact List.mem_cons_self
  exact ⟨fun h => h ▸ m, fun t => Classical.byContradiction fun ne =>
    (F.together _ _ ne).disjoint F.nodup m t⟩

noncomputable def partition : Partition d p F.Slots where
  nodup := F.nodup
  finite := F.exhaustive
  part := F.part
  owner := F.owner
  owns := F.owns
  occurs := F.occurs

/-- Lemma 2.3 with named occurrences. The ordinary input need only be
a legal history. Its drawing is supplied by the coordinates theorem. -/
theorem simultaneous (h : Plot d x p l y) :
    ∃ s, F.partition.Context x y s ∧
      Run (P := Macro.rules F.part) (read x) s (read y) ∧
      Exchange l (Macro.expand F.part s) ∧
      ∀ t, F.partition.Context x y t → Exchange s t :=
  (F.partition.simultaneous h).mp F.together

end Selected
end WeakUnits.Rewriting
