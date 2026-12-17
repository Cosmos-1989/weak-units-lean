module
public import WeakUnits.Subboard

@[expose] public section

/-! # Restriction of compatible replacements along an embedded drawing -/
namespace WeakUnits.Rewriting
open Orders Cube
variable {P : Rules} {Z : Three P} {A D : Board P} {u v : Bool}
    {a b c d : Action Z}

theorem Compatible.of_together (p : a.atSide u = A.state) (q : b.atSide v = A.state)
    (r : Occurrence A ((Z.side u).insert (a.rule ())) (a.Support A u))
    (t : Occurrence A ((Z.side v).insert (b.rule ())) (b.Support A v))
    (h : Together A.order r.block t.block) : Compatible a u b v := by
  let z := duo (a.rule ()) (b.rule ())
  let s := duo u v
  let S := duo (a.Support A u) (b.Support A v)
  let occ : ∀ i, Occurrence A ((Z.entry z s).insert i) (S i) := fun
    | false => r
    | true => t
  have pairs : ∀ i j, i ≠ j → Together A.order (occ i).block (occ j).block := by
    intro i j e
    cases i <;> cases j
    · contradiction
    · exact h
    · exact Or.symm h
    · contradiction
  obtain ⟨x,f,g,k,_⟩ := simultaneous_context (Z.complete z s) S occ pairs
  let C : Cube Z Bool := ⟨z,x⟩
  have w : C.Positioned A s f := g
  exact ⟨C,action_eq ((C.edge_incident s false).trans w.base) p rfl
    (fun i => w.support.trans (k i false)),
    action_eq ((C.edge_incident s true).trans w.base) q rfl
    (fun i => w.support.trans (k i true))⟩

theorem Subboard.reflect (B : Subboard A D)
    (p : a.atSide u = A.state) (q : b.atSide v = A.state)
    (l : c.atSide u = D.state)
    (sa : ∀ i, c.Support D u (B.inc i) ↔ a.Support A u i)
    (sb : ∀ i, d.Support D v (B.inc i) ↔ b.Support A v i)
    (h : Compatible c u d v) : Compatible a u b v := by
  obtain ⟨r⟩ := action_occurrence p
  obtain ⟨t⟩ := action_occurrence q
  obtain ⟨x⟩ := action_occurrence l
  obtain ⟨y⟩ := action_occurrence (h.meet.symm.trans l)
  exact Compatible.of_together p q r t (B.together r.occurs t.occurs
    (fun i => (x.support _).trans ((sa i).trans (r.support _).symm))
    (fun i => (y.support _).trans ((sb i).trans (t.support _).symm)) (h.together l x y))

variable {I J : Type}

theorem project_segment {g : J → I} (inj : Function.Injective g) (l : List J) :
    (l.map g).filterMap (preimage g) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.filterMap_cons,(preimage_iff inj).mpr rfl]
    exact congrArg (List.cons _) ih

theorem project_middle {g : J → I} (inj : Function.Injective g) {p : List J} {l r : List I}
    (all : ∀ i, i ∈ p) (nd : (l ++ p.map g ++ r).Nodup) :
    (l ++ p.map g ++ r).filterMap (preimage g) = p := by
  obtain ⟨n,_,right⟩ := List.pairwise_append.mp nd
  have left := (List.pairwise_append.mp n).2.2
  have mem (i) : g i ∈ p.map g := List.mem_map.mpr ⟨i,all i,rfl⟩
  have empty (k : List I) (s : ∀ i ∈ k, ∀ j, i ≠ g j) :
      k.filterMap (preimage g) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro a m
    cases h : preimage g a with
    | none => rfl
    | some j => exact False.elim (s a m j ((preimage_iff inj).mp h))
  have m := empty l (fun i a j => left i a (g j) (mem j))
  have n' := empty r (fun i a j => Ne.symm (right _ (List.mem_append_right l (mem j)) i a))
  rw [List.filterMap_append,List.filterMap_append,m,n',project_segment inj]
  simp

theorem segment_board {x y : Line P.Edge} {l q r : List D.Event} {k : History P} {pos : Nat}
    (e : D.order = l ++ q ++ r) (h : Interior D.tile pos x q k y) :
    ∃ (A : Board P) (B : Subboard A D), A.input = x ∧ A.output = y ∧ A.steps = k ∧
      A.order.map B.inc = q := by
  let g : {a // a ∈ q} → D.Event := Subtype.val
  have inj : Function.Injective g := fun _ _ e => Subtype.ext e
  have m : q.attach.map g = q := by simp [g]
  have nd := D.nodup
  rw [e] at nd
  have n : (q.attach.map g).Nodup := by
    rw [m]; exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  have n' : q.attach.Nodup := (List.pairwise_map.mp n).imp (fun t u => t (congrArg g u))
  have p := h.plot
  have pl : Plot ((Tile.relative pos ∘ D.tile) ∘ g) x q.attach k y :=
    Plot.rename g (by rw [m]; exact p)
  let A : Board P := ⟨_,_,x,y,q.attach,k,n',List.mem_attach _,pl⟩
  have a : D.order = l ++ q.attach.map g ++ r := by rw [m,e]
  have b : D.order.filterMap (preimage g) = A.order := by
    rw [a]; exact project_middle inj (List.mem_attach _) (a ▸ D.nodup)
  have c : ∀ i j, overlap A.tile i j → overlap D.tile (g i) (g j) := by
    rintro i j ⟨t,ti,tj⟩
    exact ⟨_,(Tile.translate (h.offset _ i.property)).mp ti,
      (Tile.translate (h.offset _ j.property)).mp tj⟩
  exact ⟨A,⟨g,inj,b,c⟩,rfl,rfl,rfl,m⟩

end WeakUnits.Rewriting
