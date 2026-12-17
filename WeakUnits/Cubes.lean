module
public import WeakUnits.FaceRestriction

@[expose] public section

/-!
# Cubes of three-dimensional replacements

Each coordinate carries a generating three-cell. Its boundary histories
are parallel full two-cells. A cube is a linear context with a generating
three-cell assigned to each hole. Its vertices substitute the chosen
sides and its faces perform partial substitution.
-/
namespace WeakUnits.Rewriting

variable {P : Rules} {I J K : Type}

/-- The exterior edge boundaries are common to the two full sides.
False selects the source and true selects the target. -/
structure Three (P : Rules) where
  shape : Signature P.Edge
  side : Bool → Fill shape P.sig
  full : ∀ b, (side b).Complete

namespace Three
variable (Z : Three P) (z : I → Z.shape.Box)

abbrev arity : Signature P.Edge where
  Box := I
  input i := Z.shape.input (z i)
  output i := Z.shape.output (z i)
  positive i := Z.shape.positive (z i)
  coPositive i := Z.shape.coPositive (z i)

def entry (s : I → Bool) : Fill (Z.arity z) P.sig where
  insert i := (Z.side (s i)).insert (z i)
  src i := (Z.side (s i)).src (z i)
  dst i := (Z.side (s i)).dst (z i)

theorem complete (s : I → Bool) : (Z.entry z s).Complete := fun i => Z.full (s i) (z i)
end Three

structure Cube (Z : Three P) (I : Type) where
  rule : I → Z.shape.Box
  ctx : Context P (Z.arity rule)

abbrev Action (Z : Three P) := Cube Z Unit
abbrev Square (Z : Three P) := Cube Z Bool

noncomputable def preimage (g : J → I) (a : I) : Option J := by
  classical
  exact if h : ∃ j, g j = a then some h.choose else none

theorem preimage_iff {g : J → I} (inj : Function.Injective g) {a : I} {j : J} :
    preimage g a = some j ↔ a = g j := by
  unfold preimage
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec.symm,fun e => inj (h.choose_spec.trans e)⟩
  · rename_i h
    exact ⟨fun e => by contradiction,fun e => False.elim (h ⟨j,e.symm⟩)⟩

theorem preimage_comp {g : J → I} {f : K → J} (inj : Function.Injective g)
    (mon : Function.Injective f) (a : I) :
    (preimage g a).bind (preimage f) = preimage (g ∘ f) a := by
  cases e : preimage g a with
  | some j =>
    rw [(preimage_iff inj).mp e]
    change preimage f j = _
    cases p : preimage f j with
    | some k =>
      exact ((preimage_iff (inj.comp mon)).mpr (congrArg g ((preimage_iff mon).mp p))).symm
    | none =>
      cases q : preimage (g ∘ f) (g j) with
      | none => rfl
      | some k =>
        exact p.symm.trans ((preimage_iff mon).mpr (inj ((preimage_iff (inj.comp mon)).mp q)))
  | none =>
    cases q : preimage (g ∘ f) a with
    | none => rfl
    | some k =>
      have h : preimage g a = some (f k) :=
        (preimage_iff inj).mpr ((preimage_iff (inj.comp mon)).mp q)
      rw [e] at h
      contradiction

namespace Cube
variable {Z : Three P} (C : Cube Z I)

noncomputable def vertex (s : I → Bool) := C.ctx.fill (Z.entry C.rule s)

noncomputable def keep (g : J → I) (inj : Function.Injective g) :
    Keep P (Z.arity C.rule) (Z.arity (C.rule ∘ g)) where
  key := preimage g
  onto j := ⟨g j,(preimage_iff inj).mpr rfl⟩
  inj a b := ((preimage_iff inj).mp a).trans ((preimage_iff inj).mp b).symm
  src h := by rw [(preimage_iff inj).mp h]; rfl
  dst h := by rw [(preimage_iff inj).mp h]; rfl

theorem agrees (s : I → Bool) (g : J → I) (inj : Function.Injective g) :
    (C.keep g inj).Agrees (Z.entry C.rule s) (Z.entry (C.rule ∘ g) (s ∘ g)) := by
  intro i j h
  rw [(preimage_iff inj).mp h]
  rfl

noncomputable def face (s : I → Bool) (g : J → I) (inj : Function.Injective g) : Cube Z J :=
  ⟨C.rule ∘ g,C.ctx.restrict (C.keep g inj) (Z.entry C.rule s)⟩

theorem vertex_face (s : I → Bool) (g : J → I) (inj : Function.Injective g) :
    (C.face s g inj).vertex (s ∘ g) = C.vertex s :=
  C.ctx.restrict_fill _ _ (C.agrees s g inj)

theorem face_face (s : I → Bool) (g : J → I) (inj : Function.Injective g)
    (f : K → J) (mon : Function.Injective f) :
    (C.face s g inj).face (s ∘ g) f mon = C.face s (g ∘ f) (inj.comp mon) := by
  have t := C.ctx.restrict_twice (C.keep g inj) (Z.entry C.rule s)
    ((C.face s g inj).keep f mon) (C.keep (g ∘ f) (inj.comp mon))
    (C.agrees s g inj) (preimage_comp inj mon)
  exact congrArg (Cube.mk (C.rule ∘ g ∘ f)) t

theorem face_congr {s t : I → Bool} (g : J → I) (inj : Function.Injective g)
    (e : ∀ i, (∀ j, i ≠ g j) → s i = t i) : C.face s g inj = C.face t g inj := by
  apply congrArg (Cube.mk (C.rule ∘ g))
  apply Context.restrict_same
  intro i h
  have eq := e i fun j f => by
    have p : (C.keep g inj).key i = some j := (preimage_iff inj).mpr f
    rw [h] at p
    contradiction
  change (Z.side (s i)).insert (C.rule i) = (Z.side (t i)).insert (C.rule i)
  rw [eq]

theorem point_inj (i : I) : Function.Injective (fun _ : Unit => i) := by
  rintro ⟨⟩ ⟨⟩ _; rfl

noncomputable def edge (s : I → Bool) (i : I) : Action Z :=
  C.face s (fun _ : Unit => i) (point_inj i)

theorem edge_congr {s t : I → Bool} (i : I) (e : ∀ j, j ≠ i → s j = t j) :
    C.edge s i = C.edge t i := C.face_congr _ _ (fun j h => e j (h ()))

theorem edge_face (s : I → Bool) (g : J → I) (inj : Function.Injective g) (j : J) :
    (C.face s g inj).edge (s ∘ g) j = C.edge s (g j) :=
  C.face_face s g inj _ (point_inj j)

noncomputable def atSide (a : Action Z) (b : Bool) := a.vertex (fun _ => b)

theorem edge_incident (s : I → Bool) (i : I) : (C.edge s i).atSide (s i) = C.vertex s :=
  C.vertex_face s _ (point_inj i)

end Cube
end WeakUnits.Rewriting
