module
public import WeakUnits.TopOrder

@[expose] public section

/-! # Square swapping expressed by direct substitution on lists -/
namespace WeakUnits.Rewriting.Syntax

variable {P : Rules} {Z : Three P} {I : Type}

/-- At coordinate i leave a single open hole. Every other coordinate
is replaced by its indicated side. -/
noncomputable def insert (C : Cube Z I) (s : I → Bool) (i : I)
    (r : I ⊕ P.Box) : History (slots P (Z.arity (fun _ : Unit => C.rule i))).rules := by
  classical
  exact match r with
  | .inr b => [⟨[],.inr b,[]⟩]
  | .inl j => if j = i then [⟨[],.inl (),[]⟩] else
      ((Z.side (s j)).insert (C.rule j)).steps.map (fun a => ⟨a.left,.inr a.rule,a.right⟩)

noncomputable def project (C : Cube Z I) (s : I → Bool) (i : I)
    (l : History (slots P (Z.arity C.rule)).rules) :=
  l.flatMap fun a => (insert C s i a.rule).map (Step.pad a.left a.right)

def Edge (C : Cube Z I) (s : I → Bool) (i : I) (a : Action Z) : Prop :=
  ∃ p : Path (slots P (Z.arity C.rule)).rules, C.ctx.cell = Cell.ofPath p ∧
    ∃ (q : Path (slots P (Z.arity (fun _ : Unit => C.rule i))).rules) (ok : Linear q.steps),
      a = ⟨fun _ => C.rule i,Context.ofPath q ok⟩ ∧ q.src = p.src ∧ q.steps = project C s i p.steps

def Pair (a : Action Z) (u : Bool) (b : Action Z) (v : Bool) : Prop :=
  ∃ C : Square Z, Edge C (duo u v) false a ∧ Edge C (duo u v) true b

def ExchangePair (a b c d : Action Z) : Prop :=
  ∃ S : Square Z, Edge S (duo false false) false a ∧ Edge S (duo true false) true b ∧
    Edge S (duo false false) true c ∧ Edge S (duo false true) false d

variable {a b c d : Action Z} {u v : Bool}

theorem project_eq (C : Cube Z I) (s : I → Bool) (i : I) (l) :
    project C s i l = ((C.keep _ (Cube.point_inj i)).cut (Z.entry C.rule s)).expand l := by
  classical
  let K := C.keep _ (Cube.point_inj i)
  let F := Z.entry C.rule s
  have eq (r) : insert C s i r = ((K.cut F).insert r).steps := by
    rcases r with j|b
    · by_cases e : j = i
      · have m : K.key j = some () := (preimage_iff (Cube.point_inj i)).mpr e
        rw [K.cut_hit F m]
        simp [insert,e,Path.box,Path.ofStep]
      have m : K.key j = none := by
        cases t : K.key j with
        | none => rfl
        | some x => exact False.elim (e ((preimage_iff (Cube.point_inj i)).mp t))
      rw [K.cut_miss F m]
      simp only [insert,ite_eq_right e]
      rfl
    · rfl
  unfold project
  simp only [eq]
  rfl

theorem edge_iff {C : Cube Z I} {s : I → Bool} {i : I} : Edge C s i a ↔ C.edge s i = a := by
  let K := C.keep _ (Cube.point_inj i)
  let F := Z.entry C.rule s
  constructor
  · rintro ⟨p,e,q,ok,rfl,t,h⟩
    apply congrArg (Cube.mk (fun _ : Unit => C.rule i))
    apply Context.ext
    change (K.cut F).act C.ctx.cell = Cell.ofPath q
    rw [e,Fill.act_mk]
    exact Cell.eq.mpr ⟨t.symm,by rw [h,project_eq]; exact .refl _⟩
  intro e
  obtain ⟨p,t,h⟩ := C.ctx.valid
  refine ⟨p,t,(K.cut F).path p,K.linear F h,e.symm.trans ?_,rfl,(project_eq _ _ _ _).symm⟩
  apply congrArg (Cube.mk (fun _ : Unit => C.rule i))
  exact Context.ext ((congrArg (K.cut F).act t).trans (Fill.act_mk _ _))

theorem pair_iff : Pair a u b v ↔ Compatible a u b v := by simp only [Pair,edge_iff,Compatible]

theorem swap_iff : ExchangePair a b c d ↔ Swap a b c d := by
  simp only [ExchangePair,edge_iff,Swap,Cube.row,Cube.col]

theorem signed_cube (i : I) (f : I → Action Z) (s : I → Bool) :
    (∀ j k, j ≠ k → Pair (f j) (s j) (f k) (s k)) ↔
    ∃ C : Cube Z I, (∀ j, Edge C s j (f j)) ∧
      ∀ T : Cube Z I, (∀ j, Edge T s j (f j)) → T = C := by
  simp only [pair_iff,edge_iff]
  constructor
  · intro pair
    have meet (j) : (f j).atSide (s j) = (f i).atSide (s i) := by
      by_cases e : j = i
      · rw [e]
      exact (pair j i e).meet
    obtain ⟨C,_,h,_⟩ := Cube.assemble _ f s meet pair
    exact ⟨C,h,fun T g => Cube.corner_ext i (fun j => (g j).trans (h j).symm)⟩
  rintro ⟨C,h,_⟩ j k ne
  rw [← h j,← h k]
  exact C.pair s ne

theorem square_unique {a b c d c' d' : Action Z} (h : ExchangePair a b c d)
    (k : ExchangePair a b c' d') : c = c' ∧ d = d' :=
  (swap_iff.mp h).unique (swap_iff.mp k)

theorem braid {a b c d e f g h i : Action Z}
    (x : ExchangePair a b d e) (y : ExchangePair e c f g) (z : ExchangePair d f h i) :
    ∃ j k l, ExchangePair b c j k ∧ ExchangePair a j h l ∧ ExchangePair l k i g := by
  simp only [swap_iff] at *
  exact x.braid y z

end WeakUnits.Rewriting.Syntax
