module
public import WeakUnits.DirectRepresentative

@[expose] public section

/-! # Naturality of a family of inverse weak equivalences up to presheaf homotopy -/

namespace WeakUnits.Theta.Positive
open Ordinary (Category Relative RelFun Zigzag)
open Rect.Multi (diagrams)
open Pasting (HEquiv)
noncomputable section
universe i j
variable {C : Cat} {X Y Z : Pre C} {J : Category.{i,j}} {P : Pre C → Prop}

/-- A homotopy in the mapping space of presheaves. -/
def Related (f g : Transform X Y) := (X.maps Y).cls f.plain = (X.maps Y).cls g.plain

namespace Related
variable {r s t : Transform X Y}

theorem refl (r : Transform X Y) : Related r r := rfl
theorem symm (e : Related r s) : Related s r := Eq.symm e
theorem trans (e : Related r s) (h : Related s t) : Related r t := Eq.trans e h

theorem pre (e : Related r s) (p : Transform Z X) : Related (p.thenMap r) (p.thenMap s) :=
  congrArg (p.into Y).components e

theorem post (e : Related r s) (p : Transform Y Z) : Related (r.thenMap p) (s.thenMap p) :=
  congrArg (p.out X).components e

end Related

/-- Natural in the homotopy category of diagrams. The homotopy is
through transformations of entire presheaves. -/
structure HomotopyChange (u v : Ordinary.Fun J (diagrams P).toCategory) where
  val : ∀ a, Transform (u.obj a).val (v.obj a).val
  equiv : ∀ a x, HEquiv ((val a).val x)
  natural : ∀ {a b} (f : J.Hom a b),
    Related ((u.map f).thenMap (val b)) ((val a).thenMap (v.map f))

namespace HomotopyChange
variable {u v w : Ordinary.Fun J (diagrams P).toCategory}

def id (u : Ordinary.Fun J (diagrams P).toCategory) : HomotopyChange u u where
  val _ := Transform.id _
  equiv _ _ := ⟨Pasting.identity _,.refl _,.refl _⟩
  natural _ := rfl

def compose (p : HomotopyChange u v) (q : HomotopyChange v w) : HomotopyChange u w where
  val a := (p.val a).thenMap (q.val a)
  equiv a x := (p.equiv a x).comp (q.equiv a x)
  natural {a b} f := ((p.natural f).post (q.val b)).trans ((q.natural f).pre (p.val a))

/-- Inverses can be chosen separately at each object. Naturality
of their classes follows by cancelling the given equivalences. -/
theorem inverse (p : HomotopyChange u v) (k : ∀ T, P T → InjectiveFibrant T) :
    ∃ q : HomotopyChange v u,
      (∀ a, Related ((p.val a).thenMap (q.val a)) (Transform.id _)) ∧
      (∀ a, Related ((q.val a).thenMap (p.val a)) (Transform.id _)) := by
  have data (a) := Rect.Direct.inverse (k _ (u.obj a).property) (k _ (v.obj a).property)
    (p := p.val a) (p.equiv a)
  let r := fun a => (data a).choose
  have e (a) : Related ((p.val a).thenMap (r a)) (Transform.id _) :=
    (data a).choose_spec.2.1
  have h (a) : Related ((r a).thenMap (p.val a)) (Transform.id _) :=
    (data a).choose_spec.2.2
  refine ⟨⟨r,fun a => (data a).choose_spec.1,?_⟩,e,h⟩
  intro a b f
  exact (((h a).post ((v.map f).thenMap (r b))).symm.trans
    (((p.natural f).symm.pre (r a)).post (r b))).trans
      ((e b).pre ((r a).thenMap (u.map f)))

theorem flatten {I : Relative.{i,j}} {u v : RelFun I (diagrams P)}
    (k : ∀ T, P T → InjectiveFibrant T) (d : Zigzag u v) :
    Nonempty (HomotopyChange (P := P) u.toFun v.toFun) := by
  induction d with
  | step e => exact ⟨⟨e.val,e.weak,fun f => by
      exact congrArg (fun a => (Pre.maps _ _).cls
        (Transform.plain a)) (e.natural f)⟩⟩
  | refl u => exact ⟨id _⟩
  | rev _ ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨q,_⟩ := p.inverse k
    exact ⟨q⟩
  | join _ _ ih jh =>
    obtain ⟨p⟩ := ih
    obtain ⟨q⟩ := jh
    exact ⟨p.compose q⟩

end HomotopyChange

end
end WeakUnits.Theta.Positive
