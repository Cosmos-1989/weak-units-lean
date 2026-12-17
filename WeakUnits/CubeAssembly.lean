module
public import WeakUnits.CubeSupports

@[expose] public section

/-! # Assembling the unique cube at a signed vertex (Lemma 3.1) -/
namespace WeakUnits.Rewriting

def duo {α : Type} (a b : α) : Bool → α
  | false => a
  | true => b

@[simp] theorem duo_left {α : Type} (a b : α) : duo a b false = a := rfl
@[simp] theorem duo_right {α : Type} (a b : α) : duo a b true = b := rfl

theorem duo_inj {α : Type} {a b : α} (ne : a ≠ b) : Function.Injective (duo a b) := by
  intro i j k
  cases i <;> cases j
  · rfl
  · exact False.elim (ne k)
  · exact False.elim (ne k.symm)
  · rfl

variable {P : Rules} {Z : Three P} {I : Type} {D : Board P}
  {a b : Action Z} {u v : Bool}

def Compatible (a : Action Z) (u : Bool) (b : Action Z) (v : Bool) : Prop :=
  ∃ S : Square Z, S.edge (duo u v) false = a ∧ S.edge (duo u v) true = b

theorem Compatible.symm (h : Compatible a u b v) : Compatible b v a u := by
  obtain ⟨S,rfl,rfl⟩ := h
  have e : duo u v ∘ duo true false = duo v u := by funext i; cases i <;> rfl
  have inj := duo_inj (show true ≠ false by decide)
  exact ⟨S.face (duo u v) _ inj,by rw [← e,Cube.edge_face]; rfl,
    by rw [← e,Cube.edge_face]; rfl⟩

theorem Compatible.meet (h : Compatible a u b v) : a.atSide u = b.atSide v := by
  obtain ⟨S,rfl,rfl⟩ := h
  exact (S.edge_incident (duo u v) false).trans (S.edge_incident (duo u v) true).symm

theorem Compatible.separate (h : Compatible a u b v) (e : a.atSide u = D.state)
    {x : D.Event} (m : a.Support D u x) (n : b.Support D v x) : False := by
  obtain ⟨S,rfl,rfl⟩ := h
  obtain ⟨_,p⟩ := Cube.positioned ((S.edge_incident (duo u v) false).symm.trans e)
  exact p.disjoint (show false ≠ true by decide) m n

theorem Compatible.together (h : Compatible a u b v) (e : a.atSide u = D.state)
    (r : Occurrence D ((Z.side u).insert (a.rule ())) (a.Support D u))
    (t : Occurrence D ((Z.side v).insert (b.rule ())) (b.Support D v)) :
    Together D.order r.block t.block := by
  obtain ⟨S,rfl,rfl⟩ := h
  obtain ⟨_,p⟩ := Cube.positioned ((S.edge_incident (duo u v) false).symm.trans e)
  exact p.together (show false ≠ true by decide) r t

namespace Cube

theorem pair (C : Cube Z I) (s : I → Bool) {i j : I} (ne : i ≠ j) :
    Compatible (C.edge s i) (s i) (C.edge s j) (s j) := by
  have t : s ∘ duo i j = duo (s i) (s j) := by funext b; cases b <;> rfl
  exact ⟨C.face s _ (duo_inj ne),by rw [← t,edge_face]; rfl,by rw [← t,edge_face]; rfl⟩

/-- The general statement allows any set of signs. At a fixed state
the disjoint nonempty supports already force a finite family. -/
theorem assemble (x : Cell P) (a : I → Action Z) (s : I → Bool)
    (incident : ∀ i, (a i).atSide (s i) = x)
    (pairs : ∀ i j, i ≠ j → Compatible (a i) (s i) (a j) (s j)) :
    ∃ C : Cube Z I, C.vertex s = x ∧ (∀ i, C.edge s i = a i) ∧
      ∀ T : Cube Z I, T.vertex s = x → (∀ i, T.edge s i = a i) → T = C := by
  obtain ⟨D,rfl⟩ := Board.exists_state x
  let z := fun i => (a i).rule ()
  let r := fun i => Classical.choice (action_occurrence (incident i))
  obtain ⟨t,c,h,f,_⟩ := simultaneous_context (Z.complete z s)
    (fun i => (a i).Support D (s i)) r
    (fun i j ne => (pairs i j ne).together (incident i) (r i) (r j))
  let C : Cube Z I := ⟨z,t⟩
  have p : C.Positioned D s c := h
  have e (i) : C.edge s i = a i :=
    action_eq ((C.edge_incident s i).trans p.base) (incident i) rfl
      (fun x => p.support.trans (f x i))
  exact ⟨C,p.base,e,fun T v w => unique_corner v p.base (fun i => (w i).trans (e i).symm)⟩

theorem corner_ext {C T : Cube Z I} {s : I → Bool} (i : I)
    (e : ∀ j, C.edge s j = T.edge s j) : C = T := by
  obtain ⟨D,h⟩ := Board.exists_state (C.vertex s)
  have w : T.vertex s = C.vertex s :=
    (T.edge_incident s i).symm.trans ((congrArg (fun a => a.atSide (s i)) (e i).symm).trans
      (C.edge_incident s i))
  exact unique_corner h.symm (w.trans h.symm) e

end Cube
end WeakUnits.Rewriting
