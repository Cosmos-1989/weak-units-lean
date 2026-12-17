module

public import WeakUnits.Globular

@[expose] public section

/-!
# Total pasting on matched four-cell boundaries

The lower skeleton supplies laws on its three-arrows. We derive, for every
matched triple and rectangle of boundaries, the existence of both orders
of evaluation at **one common output boundary**. Thus the equalities in
`Fibres.Strict` apply without any extra matching assumptions at intermediate
stages. Direction 3 is handled by literal matching of middle three-arrows.
-/

namespace WeakUnits.Matching

open WeakUnits.Globular WeakUnits.Fibres
universe u v
variable {A : Type u} {S : Skeleton A}

/-- The part of the usual strict three-dimensional calculus needed here.
Below a composition level the faces are unchanged. At the level itself the
exterior faces remain. Above it the face maps preserve composition. A
witness f for the higher face formula is only used on matching inputs. -/
structure LowerLaws (S : Skeleton A) : Prop where
  below : ∀ i j, i < j → ∀ a b, S.tgt j a = S.src j b →
    S.src i (S.join j a b) = S.src i a ∧ S.tgt i (S.join j a b) = S.tgt i a
  ends : ∀ i a b, S.tgt i a = S.src i b →
    S.src i (S.join i a b) = S.src i a ∧ S.tgt i (S.join i a b) = S.tgt i b
  above : ∀ i j, i < j → ∃ f : S.face j → S.face j → S.face j,
    ∀ a b, S.tgt i a = S.src i b →
      S.src j (S.join i a b) = f (S.src j a) (S.src j b) ∧
      S.tgt j (S.join i a b) = f (S.tgt j a) (S.tgt j b)
  assoc : ∀ i a b c, S.tgt i a = S.src i b → S.tgt i b = S.src i c →
    S.join i (S.join i a b) c = S.join i a (S.join i b c)
  interchange : ∀ i j, i < j → ∀ a b c d,
    S.tgt j a = S.src j b → S.tgt j c = S.src j d →
    S.tgt i a = S.src i c → S.tgt i b = S.src i d →
    S.join i (S.join j a b) (S.join j c d) = S.join j (S.join i a c) (S.join i b d)

private theorem pair_eq {a b : Pair S} (h : a.fst = b.fst) (k : a.snd = b.snd) :
    a = b := by
  cases a with | mk x y _ =>
  cases b with | mk z w _ =>
  change x = z at h
  change y = w at k
  cases h; cases k; rfl

variable {i j : Fin 4} {a b c d : Pair S}

private theorem low (hi : i.val < 3) :
    Match i a b ↔ S.tgt ⟨i.val, hi⟩ a.fst = S.src ⟨i.val, hi⟩ b.fst := by
  unfold Match
  split <;> first | exact Iff.rfl | contradiction

private theorem low_snd (hi : i.val < 3) (ab : Match i a b) :
    S.tgt ⟨i.val, hi⟩ a.snd = S.src ⟨i.val, hi⟩ b.snd :=
  (a.parallel _).2.symm.trans (((low hi).mp ab).trans (b.parallel _).1)

private theorem top (hi : ¬ i.val < 3) :
    Match i a b ↔ a.snd = b.fst := by
  unfold Match
  split <;> first | exact Iff.rfl | contradiction

private theorem low_out (hi : i.val < 3) (ab : Match i a b) :
    (output ab).fst = S.join ⟨i.val, hi⟩ a.fst b.fst ∧
    (output ab).snd = S.join ⟨i.val, hi⟩ a.snd b.snd := by
  unfold output
  split
  · exact ⟨rfl, rfl⟩
  · contradiction

private theorem top_out (hi : ¬ i.val < 3) (ab : Match i a b) :
    (output ab).fst = a.fst ∧ (output ab).snd = b.snd := by
  unfold output
  split
  · contradiction
  · exact ⟨rfl, rfl⟩

/-- Both bracketings exist, with equal output, on *any* two successive matches. -/
theorem triple (L : LowerLaws S) (ab : Match i a b) (bc : Match i b c) :
    ∃ (l : Match i (output ab) c) (r : Match i a (output bc)), output l = output r := by
  by_cases hi : i.val < 3
  · have hab := (low hi).mp ab
    have hbc := (low hi).mp bc
    have l : Match i (output ab) c := by
      apply (low hi).mpr
      rw [(low_out hi ab).1, (L.ends _ _ _ hab).2, hbc]
    have r : Match i a (output bc) := by
      apply (low hi).mpr
      rw [(low_out hi bc).1, (L.ends _ _ _ hbc).1, hab]
    refine ⟨l, r, pair_eq ?_ ?_⟩
    · rw [(low_out hi l).1, (low_out hi r).1, (low_out hi ab).1, (low_out hi bc).1]
      exact L.assoc _ _ _ _ hab hbc
    · rw [(low_out hi l).2, (low_out hi r).2, (low_out hi ab).2, (low_out hi bc).2]
      exact L.assoc _ _ _ _ (low_snd hi ab) (low_snd hi bc)
  · have l := (top hi).mpr ((top_out hi ab).2.trans ((top hi).mp bc))
    have r := (top hi).mpr (((top hi).mp ab).trans (top_out hi bc).1.symm)
    refine ⟨l, r, pair_eq ?_ ?_⟩
    · rw [(top_out hi l).1, (top_out hi r).1, (top_out hi ab).1]
    · rw [(top_out hi l).2, (top_out hi r).2, (top_out hi bc).2]

/-- Every matched rectangle admits both orders of evaluation. The two
lower directions use the usual face formula and interchange. When j = 3
the intermediate matching is simply equality after applying the lower
product to the two pairs of equal middle faces. -/
theorem rectangle (L : LowerLaws S) (ij : i < j)
    (ab : Match j a b) (cd : Match j c d) (ac : Match i a c) (bd : Match i b d) :
    ∃ (l : Match i (output ab) (output cd)) (r : Match j (output ac) (output bd)),
      output l = output r := by
  have hi : i.val < 3 := Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ j.isLt)
  have hac := (low hi).mp ac
  have hbd := (low hi).mp bd
  by_cases hj : j.val < 3
  · have hab := (low hj).mp ab
    have hcd := (low hj).mp cd
    have lt : (⟨i.val,hi⟩ : Fin 3) < ⟨j.val,hj⟩ := ij
    have l : Match i (output ab) (output cd) := by
      apply (low hi).mpr
      rw [(low_out hj ab).1, (low_out hj cd).1, (L.below _ _ lt _ _ hab).2,
        (L.below _ _ lt _ _ hcd).1, hac]
    have r : Match j (output ac) (output bd) := by
      obtain ⟨f, hf⟩ := L.above _ _ lt
      apply (low hj).mpr
      rw [(low_out hi ac).1, (low_out hi bd).1, (hf _ _ hac).2, (hf _ _ hbd).1, hab, hcd]
    refine ⟨l, r, pair_eq ?_ ?_⟩
    · rw [(low_out hi l).1, (low_out hj r).1, (low_out hj ab).1, (low_out hj cd).1,
        (low_out hi ac).1, (low_out hi bd).1]
      exact L.interchange _ _ lt _ _ _ _ hab hcd hac hbd
    · rw [(low_out hi l).2, (low_out hj r).2, (low_out hj ab).2, (low_out hj cd).2,
        (low_out hi ac).2, (low_out hi bd).2]
      exact L.interchange _ _ lt _ _ _ _ (low_snd hj ab) (low_snd hj cd)
        (low_snd hi ac) (low_snd hi bd)
  · have l : Match i (output ab) (output cd) := by
      apply (low hi).mpr
      rw [(top_out hj ab).1, (top_out hj cd).1, hac]
    have r : Match j (output ac) (output bd) := by
      apply (top hj).mpr
      rw [(low_out hi ac).2, (low_out hi bd).1, (top hj).mp ab, (top hj).mp cd]
    refine ⟨l, r, pair_eq ?_ ?_⟩
    · rw [(low_out hi l).1, (top_out hj r).1, (top_out hj ab).1, (top_out hj cd).1,
        (low_out hi ac).1]
    · rw [(low_out hi l).2, (top_out hj r).2, (top_out hj ab).2, (top_out hj cd).2,
        (low_out hi bd).2]

/-- The retained boundaries of the three-skeleton. -/
abbrev Selected (S : Skeleton A) (sel : A → Prop) := {a : Pair S // Keep sel a}

variable {sel : A → Prop}

/-- Pasting laws with only the original matches as input. All intermediate
products and the common output boundary are existentially supplied *before*
the choice of four-cell labels. -/
def Matched {Y : Selected S sel → Type v} (m : Ops Y (Restricted S sel)) : Prop :=
  (∀ i (a b c : Selected S sel), Match i a.val b.val → Match i b.val c.val →
    ∃ (d e f : Selected S sel)
      (ab : Restricted S sel i a b d) (bc : Restricted S sel i b c e)
      (dc : Restricted S sel i d c f) (ae : Restricted S sel i a e f),
      ∀ (x : Y a) (y : Y b) (z : Y c), m dc (m ab x y) z = m ae x (m bc y z)) ∧
  (∀ i j, i < j → ∀ (a b c d : Selected S sel),
    Match j a.val b.val → Match j c.val d.val → Match i a.val c.val → Match i b.val d.val →
    ∃ (e f g h k : Selected S sel)
      (ab : Restricted S sel j a b e) (cd : Restricted S sel j c d f)
      (ac : Restricted S sel i a c g) (bd : Restricted S sel i b d h)
      (ef : Restricted S sel i e f k) (gh : Restricted S sel j g h k),
      ∀ (x : Y a) (y : Y b) (z : Y c) (w : Y d),
        m ef (m ab x y) (m cd z w) = m gh (m ac x z) (m bd y w))

/-- On a closed selection, the common-boundary laws imply all matched laws. -/
theorem all_pastings (L : LowerLaws S)
    (sub : ∀ i a b, S.tgt i a = S.src i b → sel a → sel b → sel (S.join i a b))
    {Y : Selected S sel → Type v} (m : Ops Y (Restricted S sel))
    (strict : Strict (P := Restricted S sel) (Y := Y) m) : Matched (Y := Y) m := by
  let lift {i} (a b : Selected S sel) (h : Match i a.val b.val) : Selected S sel :=
    ⟨output h, closed sub a.property b.property h⟩
  constructor
  · intro i a b c ab bc
    obtain ⟨l, r, eq⟩ := triple L ab bc
    let d := lift a b ab
    let e := lift b c bc
    let f := lift d c l
    have p : Restricted S sel i a b d := ⟨ab, rfl⟩
    have q : Restricted S sel i b c e := ⟨bc, rfl⟩
    have u : Restricted S sel i d c f := ⟨l, rfl⟩
    have v : Restricted S sel i a e f := ⟨r, eq.symm⟩
    exact ⟨d, e, f, p, q, u, v, strict.1 p u q v⟩
  · intro i j ij a b c d ab cd ac bd
    obtain ⟨l, r, eq⟩ := rectangle L ij ab cd ac bd
    let e := lift a b ab
    let f := lift c d cd
    let g := lift a c ac
    let h := lift b d bd
    let k := lift e f l
    have p : Restricted S sel j a b e := ⟨ab, rfl⟩
    have q : Restricted S sel j c d f := ⟨cd, rfl⟩
    have u : Restricted S sel i a c g := ⟨ac, rfl⟩
    have v : Restricted S sel i b d h := ⟨bd, rfl⟩
    have s : Restricted S sel i e f k := ⟨l, rfl⟩
    have t : Restricted S sel j g h k := ⟨r, eq.symm⟩
    exact ⟨e, f, g, h, k, p, q, u, v, s, t, strict.2 ij p q s u v t⟩

/-- Component operations with actual outputs for every matching pair,
triple and rectangle. The assumptions on fillers are those of the
fixed-fibre descent criterion, separate from the lower skeleton laws. -/
theorem selected_products_total {X : Pair S → Type v} (L : LowerLaws S)
    (R : ∀ b, Setoid (X b)) (F : Fill X (Shape S))
    (total : ∀ {i a b c} (p : Shape S i a b c) (x : X a) (y : X b), ∃ z, F p x y z)
    (uniq : ∀ {i a b c} (p : Shape S i a b c) {x x' y y' z z'},
      (R a).r x x' → (R b).r y y' → F p x y z → F p x' y' z' → (R c).r z z')
    (coh : Coherence (P := Shape S) R F)
    (sub : ∀ i a b, S.tgt i a = S.src i b → sel a → sel b → sel (S.join i a b)) :
    ∃ m : Ops (fun a => Quotient (R a.val)) (Restricted S sel),
      Matched (Y := fun a => Quotient (R a.val)) (S := S) (sel := sel) m ∧
      ∀ i (a b : Selected S sel), Match i a.val b.val →
      ∃ (c : Selected S sel) (p : Restricted S sel i a b c),
        (∀ d, Restricted S sel i a b d → d = c) ∧
        ∀ x y z, F p x y z →
          m p (Quotient.mk (R a.val) x) (Quotient.mk (R b.val) y) = Quotient.mk (R c.val) z := by
  obtain ⟨m, strict, computes⟩ := selected_products R F total uniq coh sub
  exact ⟨m, all_pastings L sub (Y := fun a => Quotient (R a.val)) m strict, computes⟩

end WeakUnits.Matching
