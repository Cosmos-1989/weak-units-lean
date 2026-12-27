module
public import WeakUnits.JointIndexView

@[expose] public section

/-! # Extending maps of diagrams by injectivity on the product site -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive
namespace JointSite
variable {Z W : Pre (site J C)}

def rows (f : Transform (bundle T) Z) : Change T (view Z) where
  val a :=
    { val := fun x => f.val (atPair a x)
      natural := fun g t => (congrArg (f.val _).app (T.one _).symm).trans
        (f.natural (pair (J.one a) g) t) }
  natural := by
    intro a b x n i t
    exact (congrArg (fun z => (f.val (atPair a x)).app (((T.res i).val x).app z))
      ((T.obj b).ident t).symm).trans (f.natural (pair i (C.unit x)) t)

def join (f : Change T (view Z)) : Transform (bundle T) Z where
  val
    | none => ⟨fun t => Empty.elim t,fun _ t => Empty.elim t⟩
    | some p => (f.val p.1).val p.2
  natural := by
    rintro (_|x) (_|y) n g t
    · cases t
    · cases g
    · cases t
    have v := act_comp Z g.1 (J.one y.1) (C.unit x.2) g.2 (((f.val y.1).val y.2).app t)
    rw [J.right,C.left] at v
    exact (f.natural g.1 _).trans ((congrArg (Z.act (pair g.1 (C.unit x.2))).app
      ((f.val y.1).natural g.2 t)).trans v)

theorem identity (K : Simp) : HEquiv (Pasting.identity K) :=
  ⟨Pasting.identity K,.refl _,.refl _⟩

theorem pointwise (i : Change R S) (e : ∀ a x, HEquiv ((i.val a).val x)) :
    ∀ z, HEquiv ((transform i).val z)
  | none => identity _
  | some p => e p.1 p.2

theorem injective (h : InjectiveFibrant Z) : Injective (view Z) := by
  intro R S i m w f
  have mon : ∀ x n, Function.Injective (@((transform i).val x).app n)
    | none, _ => fun _ _ e => e
    | some p, n => m p.1 p.2 n
  have ver : ∀ x, VerticalTest ((transform i).val x)
    | none => (identity _).vertical (mon none)
    | some p => w p.1 p.2
  obtain ⟨g,l⟩ := h (transform i) mon ver (join f)
  refine ⟨rows g,fun a x n t => ?_⟩
  exact congrArg (fun r : Transform (bundle R) Z => (r.val (atPair a x)).app t) l

/-- A pointwise equivalence may be crossed in either direction when
    representing the comparison into this single fibrant target. -/
def HasMap (Z : Pre (site J C)) (X : Pre (site J C)) : Prop :=
  ∃ f : Transform X Z, ∀ x, HEquiv (f.val x)

open Pasting (Homotopic) in
theorem eval_path {X Y : Pre C} {a b : Transform X Y}
    (h : (X.maps Y).cls a.plain = (X.maps Y).cls b.plain) (x : C.Obj) :
    Homotopic (a.val x) (b.val x) := by
  have f {s t : (X.maps Y).obj 0} (p : Components.Path (X.maps Y).edges s t) :
      Homotopic ((Transform.forget s).val x) ((Transform.forget t).val x) := by
    induction p with
    | step e =>
      obtain ⟨u,rfl,rfl⟩ := e
      exact .step ⟨fun y v => (u.val x).app (y,v),fun i y v =>
        (u.val x).natural i (y,v),fun _ => rfl,fun _ => rfl⟩
    | rev _ e => exact .symm e
    | concat _ _ e g => exact .trans e g
  exact f (Quotient.exact h)

theorem across {X Y : Pre (site J C)} (k : InjectiveFibrant Z)
    (u : Transform X Y) (v : ∀ x, HEquiv (u.val x)) : HasMap Z X ↔ HasMap Z Y := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨s,e⟩ := (Entire.into_equiv v k).onto p.plain
    rw [← Transform.plain_forget s] at e
    refine ⟨Transform.forget s,fun x => HEquiv.cancel_left (v x) ?_⟩
    exact HEquiv.transport (eval_path (a := u.thenMap (Transform.forget s))
      (b := p) e x).symm (h x)
  rintro ⟨p,h⟩
  exact ⟨u.thenMap p,fun x => (v x).comp (h x)⟩

end JointSite

end
end WeakUnits.Theta.Indexed
