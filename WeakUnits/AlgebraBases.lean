module
public import WeakUnits.ChangeAlgebra

@[expose] public section

/-! # Preservation and reflection of the two lower dimensions -/
namespace WeakUnits.Rewriting.Algebra.Hom
open Theta Interval Stack CutMaps
variable {E : Type} {A B : Algebra E} (F : Hom A B)
    {X : Stack.Board} {a : A.hom} {b : B.hom}

def Reflects := ∀ u, B.vertical.Idle (F.app u) → A.vertical.Idle u

theorem reflect_inj (h : Function.Injective F.app) : F.Reflects := by
  intro u k
  apply h
  change F.app u = B.id (B.src (F.app u)) at k
  rw [F.src,← F.unit] at k
  exact k

theorem horizontal (r : F.Reflects) (u : A.hom) : B.row.Idle (F.app u) ↔ A.row.Idle u := by
  change F.app u = B.id [] ↔ u = A.id []
  refine ⟨fun k => ?_,fun h => h ▸ F.unit _⟩
  have e : A.src u = [] := (F.src _).symm.trans ((congrArg B.src k).trans (B.src_id []))
  have l : B.vertical.Idle (F.app u) := by rw [k]; exact B.vertical.idle_unit _
  have t : A.vertical.Idle u := r u l
  exact Eq.trans t (congrArg A.id e)

theorem vertical (h : F.Reflects) (u) : B.vertical.Idle (F.app u) ↔ A.vertical.Idle u :=
  ⟨h u,fun k => by rw [show u = A.id (A.src u) from k,F.unit]; exact B.vertical.idle_unit _⟩

theorem base_pos (h : F.Reflects) (p : Label A.stack X) :
    (F.panel p).base.Positive ↔ p.base.Positive := by
  unfold Chain.Positive
  apply forall_congr'
  intro i
  unfold Chain.edge
  rw [F.base]
  exact not_congr (F.horizontal h _)

theorem string_pos (h : F.Reflects) (p : Label A.stack X) (i) :
    ((F.panel p).string i).Positive ↔ (p.string i).Positive :=
  forall_congr' fun _ => not_congr (F.vertical h _)

def project (h : F.Reflects) (e : F.app a = b) (p : Over A.stack a) : Over B.stack b where
  shape := p.shape
  label := F.panel p.label
  total := (F.total _).trans ((congrArg F.app p.total).trans e)
  basePos := (F.base_pos h _).mpr p.basePos
  live i := (F.string_pos h _ i).mpr (p.live i)

theorem mono (h : F.Reflects) (e : F.app a = b) {p q : Over A.stack a} (u : p.Refines q) :
    (F.project h e p).Refines (F.project h e q) := by
  obtain ⟨f,t,k⟩ := u
  exact ⟨f,t,(F.natural _ f).trans (congrArg F.panel k)⟩

theorem faithful (inj : Function.Injective F.app) (e : F.app a = b)
    (p q : Over A.stack a) :
    p.Refines q ↔ (F.project (F.reflect_inj inj) e p).Refines
      (F.project (F.reflect_inj inj) e q) := by
  refine ⟨F.mono _ _,?_⟩
  rintro ⟨f,t,k⟩
  exact ⟨f,t,F.injective inj ((F.natural _ f).symm.trans k)⟩

theorem project_inj (inj : Function.Injective F.app) (e : F.app a = b) :
    Function.Injective (F.project (F.reflect_inj inj) e) := by
  rintro ⟨x,p,_,_,_⟩ ⟨y,q,_,_,_⟩ k
  have t : (⟨x,F.panel p⟩ : Σ X, Label B.stack X) = ⟨y,F.panel q⟩ :=
    congrArg (fun u : Over B.stack b => (⟨u.shape,u.label⟩ : Σ X, Label B.stack X)) k
  obtain ⟨rfl,h⟩ := Sigma.mk.inj t
  obtain rfl := F.injective inj (eq_of_heq h)
  rfl

end WeakUnits.Rewriting.Algebra.Hom
