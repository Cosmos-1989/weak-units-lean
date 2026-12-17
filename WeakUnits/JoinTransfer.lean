module
public import WeakUnits.JoinDescent

@[expose] public section

/-!
# The punctured total category is conical when one factor contracts

Restriction to a full subcategory preserves the cone test when that
inclusion itself has the relative lifting property. The proof first
extends the already specified parameter values on the cone by the
terminal vertex, then extends the base relative to those parameter
values. This avoids requiring an inverse comparison functor.
-/
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
open WeakUnits.Subdivision (identity)
open WeakUnits.Theta.Descent (Acyclic)
variable {I J : Thin} {K X : Space} {V : Part X}

def slice (V : Part X) : Space where
  obj n := {x : X.obj n // V.holds x}
  pull u x := ⟨X.pull u x.val,V.stable u _ x.property⟩
  unit x := Subtype.ext (X.unit x.val)
  comp a b x := Subtype.ext (X.comp a b x.val)

def void (X : Space) : Part X := ⟨fun _ => False,fun _ _ h => h⟩

/-- Construct the parameter-dependent map by gluing the old-subcategory
component to a compatible family on the fixed parameter part. -/
theorem provide {P : I.Obj → Prop}
    (old : ∀ {n} (s : Simplex I n) (_x : X.obj n), All P s → K.obj n)
    (nat : ∀ {n m} (u : Op m n) (s : Simplex I n) (x : X.obj n) (p : All P s),
      K.pull u (old s x p) = old (thenMap u s) (X.pull u x) (p.pre u))
    (fixed : Label (total I) (void (slice V)) K)
    (glue : ∀ {n} (s : Simplex I n) (x : X.obj n) (p : All P s) (h : V.holds x),
      old s x p = fixed.val s ⟨x,h⟩ (.inl fun _ => trivial)) :
    ∃ l : Label P V K, (∀ {n} (s : Simplex I n) (x : X.obj n) (p : All P s),
      l.val s x (.inl p) = old s x p) ∧
      (∀ {n} (s : Simplex I n) (x : X.obj n) (h : V.holds x),
        l.val s x (.inr h) = fixed.val s ⟨x,h⟩ (.inl fun _ => trivial)) := by
  classical
  let val {n} (s : Simplex I n) (x : X.obj n) (d : Domain P V s x) :=
    if p : All P s then old s x p
    else fixed.val s ⟨x,d.resolve_left p⟩ (.inl fun _ => trivial)
  have first {n} (s : Simplex I n) (x : X.obj n) (p : All P s) :
      val s x (.inl p) = old s x p := dite_eq_left p
  have last {n} (s : Simplex I n) (x : X.obj n) (h : V.holds x) :
      val s x (.inr h) = fixed.val s ⟨x,h⟩ (.inl fun _ => trivial) := by
    by_cases p : All P s
    · exact (first s x p).trans (glue s x p h)
    · exact dite_eq_right p
  refine ⟨⟨val,?_⟩,first,last⟩
  intro n m u s x d
  cases d with
  | inl p =>
    exact (congrArg (K.pull u) (first s x p)).trans
      ((nat u s x p).trans (first _ _ (p.pre u)).symm)
  | inr h =>
    exact (congrArg (K.pull u) (last s x h)).trans
      ((fixed.nat u _ _ _).trans (last _ _ (V.stable u _ h)).symm)

def originMap (I : Thin) : Map (sub (cone I) (rim I)) I :=
    { app := fun
        | ⟨some i,_⟩ => i
        | ⟨none,h⟩ => False.elim h
      mono := by
        rintro ⟨x,h⟩ ⟨y,k⟩ e
        cases x <;> cases y <;> first | exact e | exact False.elim h | exact False.elim k }

def origin {n} (s : Simplex (cone I) n) (p : All (rim I) s) : Simplex I n :=
  thenMap (factor s p) (originMap I)

theorem origin_eq {n} (s : Simplex (cone I) n) (p : All (rim I) s) :
    thenMap (origin s p) (base I) = s := by
  apply map_eq
  intro i
  have aux (x) (h : rim I x) : some ((originMap I).app ⟨x,h⟩) = x := by
    cases x with
    | none => exact False.elim h
    | some => rfl
  exact aux _ _

theorem from_acyclic (Q : I.Obj → Prop) (c : Conical I) (inc : Acyclic I Q) :
    Conical (sub I Q) := by
  intro X K V kan a
  let p : Label (plus Q True) (void (slice V)) K := {
    val := fun s y h =>
      a.val (thenMap (factor s (h.resolve_right id)) (back Q)) y.val (.inr y.property)
    nat := fun u _ _ _ => a.nat u _ _ _ }
  obtain ⟨w,hw⟩ := acyclic_tip Q kan p
  have agree {n} (s : Simplex (cone (sub I Q)) n) (x : X.obj n) (h : V.holds x) :
      a.val s x (.inr h) = w.val (thenMap s (into Q)) ⟨x,h⟩ (.inl fun _ => trivial) := by
    have t := hw (thenMap s (into Q)) ⟨x,h⟩ (.inl (fun _ => image Q _)) (.inl fun _ => trivial)
    exact (congrArg (fun z => a.val z x (.inr h)) (image_inv Q s).symm).trans t
  let old {n} (s : Simplex I n) (x : X.obj n) (h : All Q s) :=
    a.val (thenMap (factor s h) (base (sub I Q))) x (.inl fun _ => True.intro)
  let fixed : Label (total I) (void (slice V)) K :=
    ⟨fun s x _ => w.val (thenMap s (base I)) x (.inl fun _ => trivial),
      fun u _ _ _ => w.nat u _ _ _⟩
  obtain ⟨l,hl,vl⟩ := provide old (fun u _ _ _ => a.nat u _ _ _) fixed
    (fun _ _ _ h => agree _ _ h)
  obtain ⟨b,hb⟩ := inc kan l
  let whole {n} (s : Simplex (cone I) n) (x : X.obj n) (h : All (rim I) s) :=
    b.val (origin s h) x (.inl fun _ => trivial)
  have glue {n} (s : Simplex (cone I) n) (x : X.obj n) (h : All (rim I) s) (e : V.holds x) :
      whole s x h = w.val s ⟨x,e⟩ (.inl fun _ => trivial) :=
    (hb (origin s h) x (.inr e) (.inl fun _ => trivial)).symm.trans
      ((vl (origin s h) x e).trans (congrArg (fun z => w.val z ⟨x,e⟩ (.inl fun _ => trivial))
        (origin_eq s h)))
  obtain ⟨a',ha',va'⟩ := provide whole (fun u _ _ _ => b.nat u _ _ _) w glue
  obtain ⟨t,ht⟩ := c kan a'
  let out : Label (total (cone (sub I Q))) V K :=
    ⟨fun s x _ => t.val (thenMap s (into Q)) x (.inl fun _ => trivial),
      fun u _ _ _ => t.nat u _ _ _⟩
  refine ⟨out,?_⟩
  intro n s x d _
  cases d with
  | inr e => exact (agree s x e).trans ((va' _ _ e).symm.trans
      (ht _ _ (.inr e) (.inl fun _ => trivial)))
  | inl h =>
    let z := origin s h
    have ez : thenMap z (base (sub I Q)) = s := origin_eq s h
    have aux (y : Simplex (cone (sub I Q)) n) (p : All (rim (sub I Q)) y) (e : y = s) :
        a.val y x (.inl p) = a.val s x (.inl h) := by subst y; rfl
    have uq : All Q (thenMap z (incl I Q)) := fun i => (z.app i).property
    let u := thenMap (thenMap z (incl I Q)) (base I)
    have hu : All (rim I) u := fun _ => True.intro
    have er : u = thenMap s (into Q) :=
      congrArg (fun v => thenMap v (into Q)) ez
    exact (aux (thenMap z (base (sub I Q))) (fun _ => True.intro) ez).symm.trans
      ((hl _ x uq).symm.trans ((hb _ x (.inl uq) (.inl fun _ => trivial)).trans
        ((ha' u x hu).symm.trans ((ht u x (.inl hu) (.inl fun _ => trivial)).trans
          (congrArg (fun v => t.val v x (.inl fun _ => trivial)) er)))))

namespace Diagram
variable {A B : Thin} (D : Diagram A B)

theorem conical (ord : FiniteOrder B) (h : Contracts A ∨ Contracts B) : Conical D.groth :=
  from_acyclic (D.old (fun _ => False)) (conical_of_contracts (D.contract h))
    (fun kan a => D.extend ord kan a)

end Diagram
end WeakUnits.Join
