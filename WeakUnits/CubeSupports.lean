module
public import WeakUnits.Cubes

@[expose] public section

/-! # A signed corner remembers its set of occupied boxes -/
namespace WeakUnits.Rewriting.Cube

variable {P : Rules} {Z : Three P} {I J : Type} {D : Board P}
  {C T : Cube Z I} {s : I → Bool} {c : D.Event → Option I}

def Positioned (C : Cube Z I) (D : Board P) (s : I → Bool) (c : D.Event → Option I) :=
  C.ctx.Placed (Z.entry C.rule s) D c

def Uses (C : Cube Z I) (D : Board P) (s : I → Bool) (i : I) (e : D.Event) : Prop :=
  ∃ c, C.Positioned D s c ∧ c e = some i

def Support (a : Action Z) (D : Board P) (b : Bool) (e : D.Event) :=
  a.Uses D (fun _ => b) () e

theorem positioned (h : C.vertex s = D.state) : ∃ c, C.Positioned D s c :=
  Context.placed_of_fill h

theorem Positioned.base (h : C.Positioned D s c) : C.vertex s = D.state :=
  Context.Placed.state h

theorem Positioned.uses (h : C.Positioned D s c) {i : I} {e : D.Event} :
    C.Uses D s i e ↔ c e = some i := by
  constructor
  · rintro ⟨b,t,w⟩
    exact Context.Placed.unique t h ▸ w
  exact fun t => ⟨c,h,t⟩

theorem Positioned.face (h : C.Positioned D s c) (g : J → I) (inj : Function.Injective g) :
    (C.face s g inj).Positioned D (s ∘ g) ((C.keep g inj).tag ∘ c) :=
  Context.Placed.restrict h (C.agrees s g inj)

theorem Positioned.support (h : C.Positioned D s c) {i : I} {e : D.Event} :
    (C.edge s i).Support D (s i) e ↔ c e = some i := by
  have g := h.face (fun _ : Unit => i) (point_inj i)
  refine g.uses.trans ?_
  change (c e).bind (preimage (fun _ : Unit => i)) = some () ↔ c e = some i
  cases c e with
  | none => simp
  | some j => exact (preimage_iff (point_inj i)).trans ⟨congrArg some,Option.some.inj⟩

theorem Positioned.occurrence (h : C.Positioned D s c) (i : I) :
    Nonempty (Occurrence D ((Z.side (s i)).insert (C.rule i))
      ((C.edge s i).Support D (s i))) := by
  obtain ⟨H⟩ := Context.Placed.panel h (Z.complete C.rule s)
  exact ⟨{ H i with support := fun e => ((H i).support e).trans h.support.symm }⟩

theorem action_occurrence {a : Action Z} {b : Bool} (h : a.atSide b = D.state) :
    Nonempty (Occurrence D ((Z.side b).insert (a.rule ())) (a.Support D b)) := by
  obtain ⟨c,t⟩ := positioned (C := a) (s := fun _ => b) h
  obtain ⟨H⟩ := Context.Placed.panel t (Z.complete _ _)
  exact ⟨{ H () with support := fun e => ((H ()).support e).trans t.uses.symm }⟩

theorem support_nonempty {a : Action Z} {b : Bool} (h : a.atSide b = D.state) :
    ∃ e, a.Support D b e := by
  obtain ⟨u⟩ := action_occurrence h
  exact u.nonempty

theorem Positioned.together (h : C.Positioned D s c) {i j : I} (ne : i ≠ j)
    (a : Occurrence D ((Z.side (s i)).insert (C.rule i)) ((C.edge s i).Support D (s i)))
    (b : Occurrence D ((Z.side (s j)).insert (C.rule j)) ((C.edge s j).Support D (s j))) :
    Together D.order a.block b.block := by
  obtain ⟨H⟩ := Context.Placed.panel h (Z.complete C.rule s)
  rw [a.same (H i) (fun _ => h.support),b.same (H j) (fun _ => h.support)]
  exact Context.Placed.together h (Z.complete C.rule s) H ne

theorem Positioned.disjoint (h : C.Positioned D s c) {i j : I} (ne : i ≠ j) {e : D.Event}
    (a : (C.edge s i).Support D (s i) e) (b : (C.edge s j).Support D (s j) e) : False :=
  ne (Option.some.inj ((h.support.mp a).symm.trans (h.support.mp b)))

theorem determined (p : C.vertex s = D.state) (q : T.vertex s = D.state)
    (rules : ∀ i, C.rule i = T.rule i)
    (supp : ∀ i e, C.Uses D s i e ↔ T.Uses D s i e) : C = T := by
  obtain ⟨c,h⟩ := positioned p
  obtain ⟨d,k⟩ := positioned q
  have eq : c = d := by
    funext e
    have u (i) : c e = some i ↔ d e = some i :=
      h.uses.symm.trans ((supp i e).trans k.uses)
    cases m : c e with
    | some i => exact ((u i).mp m).symm
    | none =>
      cases n : d e with
      | none => rfl
      | some i => exact m.symm.trans ((u i).mpr n)
  subst d
  rcases C with ⟨z,a⟩
  rcases T with ⟨z',b⟩
  have r : z = z' := funext rules
  subst z'
  exact congrArg (Cube.mk z) (Context.Placed.unique_context h k (Z.complete _ _))

theorem unique_corner (p : C.vertex s = D.state) (q : T.vertex s = D.state)
    (step : ∀ i, C.edge s i = T.edge s i) : C = T := by
  obtain ⟨c,h⟩ := positioned p
  obtain ⟨d,k⟩ := positioned q
  apply determined p q (fun i => congrArg (fun a => a.rule ()) (step i))
  intro i e
  exact (h.uses.trans h.support.symm).trans
    ((show (C.edge s i).Support D (s i) e ↔ (T.edge s i).Support D (s i) e by
      rw [step]).trans (k.support.trans k.uses.symm))

theorem action_eq {a b : Action Z} {v : Bool}
    (p : a.atSide v = D.state) (q : b.atSide v = D.state) (rule : a.rule () = b.rule ())
    (support : ∀ e, a.Support D v e ↔ b.Support D v e) : a = b :=
  determined (s := fun _ => v) p q (fun ⟨⟩ => rule) (fun ⟨⟩ => support)

end WeakUnits.Rewriting.Cube
