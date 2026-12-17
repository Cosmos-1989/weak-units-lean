module
public import WeakUnits.SlotOrdinals

@[expose] public section

/-! # Actual lists of factors and flags, including stationary slots -/
namespace WeakUnits.Cutting
open Join Words Factorizations
variable {G C E : Type} {M : Model G C} {a : C} {p q : List C}

/-- Empty strings denote identities. Every member of a nonempty string
has positive length. -/
def StringOf (T : Top M) (a : C) (p : List C) :=
  (p = [] ∧ T.count a = 0) ∨ Product T p a

theorem size (T : Top M) (D : Events M a E) : D.base.length = T.count a := by
  obtain ⟨l,g⟩ := T.rep a
  obtain ⟨_,r⟩ := D.valid.mp g
  exact ((D.orders r).1.length_eq.trans (D.size r)).trans (T.length g).symm

theorem product_pos (T : Top M) (h : Product T p a) : 0 < T.count a ∧ p ≠ [] := by
  obtain ⟨l,_,e,r⟩ := T.product_iff.mp h
  exact ⟨(T.length e).symm ▸ List.length_pos_iff.mpr r.nonempty.1,r.nonempty.2⟩

theorem blocks_length {l K} (h : Blocks M l K p) : p.length = K.length+1 := by
  induction h with
  | one => rfl
  | more _ _ _ ih => simp [shift,ih]

variable (T : Top M) (D : Events M a E) [DecidableEq E] {F H : Flags D.rel}

def Records (p : List C) (F : Flags D.rel) : Prop :=
  (p = [] ∧ T.count a = 0 ∧ F = Levels.empty _ _) ∨
    ∃ l, D.Matches p l ∧ Lists F l

theorem string_iff (p : List C) : StringOf T a p ↔ ∃ F, Records T D p F := by
  constructor
  · rintro (⟨rfl,e⟩|h)
    · exact ⟨_,.inl ⟨rfl,e,rfl⟩⟩
    obtain ⟨l,r,_⟩ := (D.factors_iff p).mp (T.product_iff.mp h)
    have c := D.matches_chain r
    exact ⟨ofChain c,.inr ⟨_,r,c.1,fun _ => Iff.rfl⟩⟩
  rintro ⟨_,⟨u,v,_⟩|⟨l,r,_⟩⟩
  · exact .inl ⟨u,v⟩
  exact .inr (T.product_iff.mpr (D.matches_factors r))

theorem records (F : Flags D.rel) : ∃ p, Records T D p F := by
  by_cases h : D.base = []
  · have z := size T D
    rw [h] at z
    refine ⟨[],.inl ⟨rfl,z.symm,Levels.ext (fun p => ⟨?_,fun e => False.elim e⟩)⟩⟩
    intro hp
    obtain ⟨x,_⟩ := (F.across hp).1
    exact List.not_mem_nil (h ▸ D.all x)
  obtain ⟨l,c⟩ := enumerate ⟨D.base,D.all⟩ F
  obtain ⟨p,r,_⟩ := (D.chain_iff h l).mp c.chain
  exact ⟨p,.inr ⟨l,r,c⟩⟩

theorem positive {l} (r : D.Matches p l) : 0 < T.count a ∧ p ≠ [] :=
  product_pos T (T.product_iff.mpr (D.matches_factors r))

theorem Records.equal (h : Records T D p F) (g : Records T D q H) : p = q ↔ F = H := by
  rcases h with ⟨rfl,e,rfl⟩|⟨l,r,u⟩ <;> rcases g with ⟨rfl,v,rfl⟩|⟨k,s,w⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact False.elim (Nat.ne_of_gt (positive T D s).1 e)
  · exact False.elim (Nat.ne_of_gt (positive T D r).1 v)
  rw [D.equal r s]
  constructor
  · rintro rfl
    exact Levels.ext fun _ => (u.mem _).symm.trans (w.mem _)
  rintro rfl
  exact u.unique w

theorem Records.finer (h : Records T D p F) (g : Records T D q H) :
    ((p = [] ∧ q = []) ∨ Finer M a p q) ↔ (∀ t, F.has t → H.has t) := by
  rcases h with ⟨rfl,e,rfl⟩|⟨l,r,u⟩ <;> rcases g with ⟨rfl,v,rfl⟩|⟨k,s,w⟩
  · exact ⟨fun _ _ z => False.elim z,fun _ => .inl ⟨rfl,rfl⟩⟩
  · exact False.elim (Nat.ne_of_gt (positive T D s).1 e)
  · exact False.elim (Nat.ne_of_gt (positive T D r).1 v)
  rw [D.refinement r s,or_iff_right (fun a => (positive T D r).2 a.1)]
  exact ⟨fun z t b => (w.mem _).mp (z.subset ((u.mem t).mpr b)),
    fun z => ordered_subset u.ordered w.ordered (fun t b => (w.mem _).mpr (z t ((u.mem t).mp b)))⟩

theorem Records.scale (h : Records T D p F) : Nonempty (Scale F p.length) := by
  rcases h with ⟨rfl,e,_⟩|⟨l,r,u⟩
  · refine ⟨Scale.nil F (fun x _ => ?_)⟩
    have t : D.base = [] := List.length_eq_zero_iff.mp ((size T D).trans e)
    exact List.not_mem_nil (t ▸ D.all x)
  have eq : p.length = l.length + 1 := by
    obtain ⟨_,_,_,_,b,rfl⟩ := r
    simp [ideals,blocks_length b]
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil D.base (List.length_pos_iff.mp
    (show 0 < D.base.length by rw [size T D]; exact (positive T D r).1))
  rw [eq]
  exact ⟨Scale.ofLists u ⟨x,trivial⟩⟩

end WeakUnits.Cutting
