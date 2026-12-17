module
public import WeakUnits.ThreeAssignment

@[expose] public section

/-!
# Interchange in the target evaluates an exchange square

Each edge of the source square is evaluated on the common linear
context. At a stationary generator both layers are idle. At a hole
one layer is the chosen generator and the other is its identity at
the corresponding endpoint. Thus either composite evaluates the
same simultaneous substitution.
-/
namespace WeakUnits.Rewriting.Assign3
open Cube
variable {P : Rules} {Z : Three P} {M : Strict3 P.Edge} {I : Type} (F : Assign3 Z M)
    (C : Cube Z I) (s : I → Bool)

noncomputable def allAt : Algebra.Hom (free (slots P (Z.arity C.rule)).rules) M.high :=
  (Z.bar C.rule).onHoles.fill.hom.thenMap F.bar.hom

noncomputable def edgeAt (i : I) : Algebra.Hom (free (slots P (Z.arity C.rule)).rules) M.high :=
  let K := C.keep (fun _ : Unit => i) (point_inj i)
  (K.cut (Z.entry C.rule s)).hom.thenMap (F.allAt (C.edge s i))

theorem all_old (a : P.Box) :
    (F.allAt C).app (Cell.box _ (.inr a)) = M.e.app (F.low.gen a) := by
  change F.bar.value ((Z.bar C.rule).onHoles.fill.act (Cell.box _ (.inr a))) = _
  rw [Fill.box]
  exact F.bar.extends_value.box (.inr a)

theorem all_new (i : I) :
    (F.allAt C).app (Cell.box _ (.inl i)) = F.gen (C.rule i) := by
  change F.bar.value ((Z.bar C.rule).onHoles.fill.act (Cell.box _ (.inl i))) = _
  rw [Fill.box]
  exact F.bar.extends_value.box (.inl (C.rule i))

theorem all_idle (x : Cell P) :
    (F.allAt C).app ((ordinary P (Z.arity C.rule)).fill.act x) = M.e.app (F.low.value x) := by
  have a : (ordinary P (Z.arity C.rule)).fill.comp (Z.bar C.rule).onHoles.fill =
      (ordinary P Z.shape).fill := Fill.ext fun _ => Fill.path_box _ _
  change F.bar.value ((Z.bar C.rule).onHoles.fill.act
    ((ordinary P (Z.arity C.rule)).fill.act x)) = _
  rw [← Fill.act_comp,a,F.old]

theorem edge_box (i : I) (a : (slots P (Z.arity C.rule)).Box) :
    (F.edgeAt C s i).app (Cell.box _ a) =
      (F.allAt (C.edge s i)).app (Cell.ofPath
        (((C.keep (fun _ : Unit => i) (point_inj i)).cut (Z.entry C.rule s)).insert a)) :=
  congrArg (F.allAt (C.edge s i)).app
    (Fill.box ((C.keep (fun _ : Unit => i) (point_inj i)).cut (Z.entry C.rule s)) a)

theorem edge_old (i : I) (a : P.Box) :
    (F.edgeAt C s i).app (Cell.box _ (.inr a)) = M.e.app (F.low.gen a) := by
  rw [F.edge_box,Keep.old]
  exact F.all_old _ _

theorem edge_hit (i : I) :
    (F.edgeAt C s i).app (Cell.box _ (.inl i)) = F.gen (C.rule i) := by
  rw [F.edge_box,Keep.cut_hit _ _ (b := ()) ((preimage_iff (point_inj i)).mpr rfl)]
  exact F.all_new _ ()

theorem edge_miss {i j : I} (n : j ≠ i) :
    (F.edgeAt C s i).app (Cell.box _ (.inl j)) =
      M.e.app (F.low.value (Cell.ofPath ((Z.side (s j)).insert (C.rule j)))) := by
  rw [F.edge_box,Keep.cut_miss _ _ (preimage_none (point_inj i) (fun _ => n)),
    ← Rename.fill_path]
  have h := F.all_idle (C.edge s i) (Cell.ofPath ((Z.entry C.rule s).insert j))
  rw [Fill.act_mk] at h
  exact h

theorem diagonal (S : Square Z) {i j : Bool} (ne : i ≠ j) (v w : Bool → Bool)
    (h : v j = false) (k : w i = true) :
    M.top (F.step (S.edge v i)) (F.step (S.edge w j)) = F.bar.value S.flat := by
  have a : ∀ b, M.t.app ((F.edgeAt S v i).app (Cell.box _ b)) =
      M.s.app ((F.edgeAt S w j).app (Cell.box _ b)) := by
    rintro (t|b)
    · have cases' : t = i ∨ t = j := by cases t <;> cases i <;> cases j <;> simp_all
      rcases cases' with rfl|rfl
      · rw [F.edge_hit,F.edge_miss _ _ ne,k,M.se,F.dst]
      · rw [F.edge_hit,F.edge_miss _ _ ne.symm,h,M.te,F.src]
    rw [F.edge_old,F.edge_old,M.te,M.se]
  have b : ∀ b, M.top ((F.edgeAt S v i).app (Cell.box _ b)) ((F.edgeAt S w j).app (Cell.box _ b))
      = (F.allAt S).app (Cell.box _ b) := by
    rintro (t|b)
    · have cases' : t = i ∨ t = j := by cases t <;> cases i <;> cases j <;> simp_all
      rcases cases' with rfl|rfl
      · rw [F.edge_hit,F.edge_miss _ _ ne,k,← F.dst,M.right,F.all_new]
      · rw [F.edge_hit,F.edge_miss _ _ ne.symm,h,← F.src,M.left,F.all_new]
    rw [F.edge_old,F.edge_old,M.top_id,F.all_old]
  exact M.layers (P := (slots P (Z.arity S.rule)).rules)
    (F.edgeAt S v i) (F.edgeAt S w j) (F.allAt S) a b S.ctx.cell

theorem swap {a b c d : Action Z} (h : Swap a b c d) :
    M.top (F.step a) (F.step b) = M.top (F.step c) (F.step d) := by
  obtain ⟨S,rfl,rfl,rfl,rfl⟩ := h
  exact (F.diagonal S (show false ≠ true by decide) (duo false false)
    (duo true false) rfl rfl).trans
    (F.diagonal S (show true ≠ false by decide) (duo false false)
      (duo false true) rfl rfl).symm

end WeakUnits.Rewriting.Assign3
