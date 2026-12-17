module
public import WeakUnits.JoinCone
public import WeakUnits.Descent

@[expose] public section

/-!
# Cone tests under passage to full subcategories

For a full subcategory defined by Q compare the smaller cone with
the full subcategory of the larger cone on Q and its tip. This gives
the cone criterion used in presheaf descent. In the other direction,
a relative lifting equivalence into a conical category makes its
source conical.
-/
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
open WeakUnits.Subdivision (identity)
open WeakUnits.Theta.Descent (Acyclic)
variable {I J : Thin} {K X : Space} {V : Part X}

def plus (Q : I.Obj → Prop) (t : Prop) : (cone I).Obj → Prop
  | none => t
  | some i => Q i

def base (I : Thin) : Map I (cone I) := ⟨some,fun e => e⟩

variable (Q : I.Obj → Prop)

def into : Map (cone (sub I Q)) (cone I) := cn (incl I Q)

def backPt : (sub (cone I) (plus Q True)).Obj → (cone (sub I Q)).Obj
  | ⟨none,_⟩ => none
  | ⟨some i,h⟩ => some ⟨i,h⟩

def back : Map (sub (cone I) (plus Q True)) (cone (sub I Q)) where
  app := backPt Q
  mono := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    cases x <;> cases y <;> exact h

theorem image (x : (cone (sub I Q)).Obj) : plus Q True ((into Q).app x) := by
  cases x with
  | none => exact True.intro
  | some i => exact i.property

theorem image_eq {n} (s : Simplex (cone I) n) (p : All (plus Q True) s) :
    thenMap (thenMap (factor s p) (back Q)) (into Q) = s := by
  apply map_eq
  intro i
  have aux (x) (h : plus Q True x) : (into Q).app ((back Q).app ⟨x,h⟩) = x := by
    cases x <;> rfl
  exact aux _ _

theorem image_inv {n} (s : Simplex (cone (sub I Q)) n) :
    thenMap (factor (thenMap s (into Q)) (fun _ => image Q _)) (back Q) = s := by
  apply map_eq
  intro i
  have aux (x) : (back Q).app ⟨(into Q).app x,image Q x⟩ = x := by cases x <;> rfl
  exact aux _

theorem plus_rim (x) : rim (sub I Q) x ↔ plus Q False ((into Q).app x) := by
  cases x with
  | none => exact Iff.rfl
  | some i => exact ⟨fun _ => i.property,fun _ => True.intro⟩

/-- A full subcategory containing the tip has the extension property. -/
theorem acyclic_tip : Acyclic (cone I) (plus Q True) := by
  intro K X V kan l
  let t := constant (cone I) (Y := cone I) none
  have below : Below (identity (cone I)) t := by
    intro i
    cases i <;> exact True.intro
  have keep (x) : plus Q True (t.app x) := True.intro
  have r := (Runs.step kan l below (fun _ e => e) (fun i _ => keep i)).mpr (Runs.land l t keep)
  obtain ⟨f,hf⟩ := r
  exact ⟨f,fun s x p _ => (hf s x p p).symm⟩

/-- Extending inside the small cone and then to the whole cone. -/
theorem acyclic_cone (h : Conical (sub I Q)) : Acyclic (cone I) (plus Q False) := by
  intro K X V kan l
  let a : Label (rim (sub I Q)) V K := {
    val := fun s x d => l.val (thenMap s (into Q)) x
      (d.imp (fun e i => (plus_rim Q _).mp (e i)) id)
    nat := fun u _ _ _ => l.nat u _ _ _ }
  obtain ⟨w,hw⟩ := h kan a
  let onCone {n} (s : Simplex (cone I) n) (x : X.obj n) (e : All (plus Q True) s) :=
    w.val (thenMap (factor s e) (back Q)) x (.inl (fun _ => trivial))
  have agrees {n} (s : Simplex (cone I) n) (x : X.obj n) (e : All (plus Q True) s)
      (d : Domain (plus Q False) V s x) : l.val s x d = onCone s x e := by
    let z := thenMap (factor s e) (back Q)
    have p : Domain (plus Q False) V (thenMap z (into Q)) x := (image_eq Q s e).symm ▸ d
    have eq (s' : Simplex (cone I) n) (d' : Domain (plus Q False) V s' x) (hs : s' = s) :
        l.val s x d = l.val s' x d' := by subst s'; rfl
    have ee : Domain (rim (sub I Q)) V z x :=
      p.imp (fun y i => (plus_rim Q _).mpr (y i)) id
    exact (eq _ p (image_eq Q s e)).trans (hw z x ee (.inl fun _ => trivial))
  classical
  let val {n} (s : Simplex (cone I) n) (x : X.obj n) (d : Domain (plus Q True) V s x) :=
    if e : All (plus Q True) s then onCone s x e
    else l.val s x (.inr (d.resolve_left e))
  have fixed {n} (s : Simplex (cone I) n) (x : X.obj n) (d : Domain (plus Q True) V s x)
      (p : Domain (plus Q False) V s x) : val s x d = l.val s x p := by
    by_cases e : All (plus Q True) s
    · exact (dite_eq_left e).trans (agrees s x e p).symm
    · exact dite_eq_right e
  have on {n} (s : Simplex (cone I) n) (x : X.obj n) (d : Domain (plus Q True) V s x)
      (e : All (plus Q True) s) : val s x d = onCone s x e := dite_eq_left e
  have nat {n m} (u : Op m n) (s : Simplex (cone I) n) (x : X.obj n)
      (d : Domain (plus Q True) V s x) :
      K.pull u (val s x d) = val (thenMap u s) (X.pull u x)
        (d.imp (fun p => p.pre u) (V.stable u x)) := by
    have d' : Domain (plus Q True) V (thenMap u s) (X.pull u x) :=
      d.imp (fun p => p.pre u) (V.stable u x)
    cases d with
    | inl e =>
      exact (congrArg (K.pull u) (on s x (.inl e) e)).trans
        ((w.nat u _ _ _).trans (on _ _ d' (e.pre u)).symm)
    | inr e =>
      exact (congrArg (K.pull u) (fixed s x (.inr e) (.inr e))).trans
        ((l.nat u _ _ _).trans (fixed _ _ d' (.inr (V.stable u _ e))).symm)
  obtain ⟨t,ht⟩ := acyclic_tip Q kan ⟨val,nat⟩
  refine ⟨t,?_⟩
  intro n s x d r
  have e : Domain (plus Q True) V s x := by
    refine d.imp (fun p i => ?_) id
    have z := p i
    cases a : (s.app i : Option I.Obj) <;> rw [a] at z <;> first | exact True.intro | exact z
  exact (fixed s x e d).symm.trans (ht _ _ e r)

end WeakUnits.Join
