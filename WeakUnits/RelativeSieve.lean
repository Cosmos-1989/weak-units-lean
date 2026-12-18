module
public import WeakUnits.RelativeSpine
public import WeakUnits.LabelSpace
public import WeakUnits.PastingTheorem
public import WeakUnits.SpineCriteria

@[expose] public section

/-! # Relative sieve lifting and the supported subshapes containing the core -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap Sub KanFibration)
variable {Z : Simp} {U V₁ : Sub K} {i : Pasting.Below U V₁}

variable {A : Boundary (restrict W X) Z} {B : Part (yo (C := C) x)} {S : Support C}

def Fills (A : Boundary (restrict W X) Z) (B : Part (yo (C := C) x)) (i : Pasting.Below U V₁) :=
  ∀ (a : PartialMap U (X.obj x)) (p : Label B (power X V₁)) (b : PartialMap V₁ Z),
    a.post (A.proj x) = b.restr i →
    (∀ {y} (f : C.hom y x) k, (p.val f k).post (A.proj y) = b) →
    p.post (test X i) = sections (power X U) B a →
    ∃ t : PartialMap V₁ (X.obj x), t.restr i = a ∧ t.post (A.proj x) = b ∧
      sections (power X V₁) B t = p

structure Good (A : Boundary (restrict W X) Z) (S : Support C) : Prop where
  allMaps : ∀ {x y n} (f : C.hom x y) (t : (X.obj y).obj n),
    (A.proj x).app ((X.act f).app t) = (A.proj y).app t
  fill : ∀ {x} (B : Part (yo (C := C) x)), S.Supported B →
    ∀ {K : Simp} {U V : Sub K} (i : Pasting.Below U V),
      (Vertical.Anodyne (Pasting.inside U V) ∨ Below (S.core x) B) → Fills A B i

def closed (W : Wide C) (X : Pre C) : Boundary (restrict W X) (Pasting.discrete Unit) :=
  ⟨fun _ => ⟨fun _ => (),fun _ _ => rfl⟩,fun _ _ _ => rfl⟩

theorem with_empty_boundary (h : Lifts (test X i) (top B)) :
    Fills (closed W X) B i := by
  intro a p b _ _ e
  obtain ⟨t,k,l⟩ := h p (yoneda (power X U) (x := x) a).label e
  exact ⟨t.point,(congrArg Label.point l).trans ((power X U).ident (x := x) a),
    Pasting.PartialMap.ext (fun _ _ => rfl),
    (congrArg (fun z => Label.restr z (top B)) t.full_label).trans k⟩

theorem good (h : SegalFibrant S X) (W : Wide C) : Good (closed W X) S := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro x B b K U V i t
  apply with_empty_boundary
  rcases t with k|k
  · exact Site.Cross.lift h.injective _ i k
  have f : Cylinders X := cylinders_of_retracts (Moving.of_injective h.injective)
  have r : S.Region (S.core x) B := ⟨S.core_supported _,b,k,fun _ w => w.1⟩
  exact (Exact.cancel f (top B) (r.from_segal f h.locality) (h.locality x)).choose_spec i

/-- Supported sieve tests before and after imposing the core lifting condition. -/
structure Tests (A : Boundary (restrict W X) Z) (S : Support C) (core : Prop) : Prop where
  allMaps : ∀ {x y n} (f : C.hom x y) (t : (X.obj y).obj n),
    (A.proj x).app ((X.act f).app t) = (A.proj y).app t
  fill : ∀ {x} (B : Part (yo (C := C) x)), S.Supported B →
    ∀ {K : Simp} {U V : Sub K} (i : Pasting.Below U V),
      (Vertical.Anodyne (Pasting.inside U V) ∨ core ∧ Below (S.core x) B) → Fills A B i

theorem Good.tests (g : Good A S) : Tests A S True :=
  ⟨g.allMaps,fun {_} B s {_ _ _} i h => g.fill B s i (h.imp_right And.right)⟩

theorem Tests.good (g : Tests A S True) : Good A S :=
  ⟨g.allMaps,fun {_} B s {_ _ _} i h => g.fill B s i (h.imp_right fun e => ⟨trivial,e⟩)⟩

theorem tests (h : InjectiveFibrant X) (S : Support C) (W : Wide C) :
    Tests (closed W X) S False := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro x B _ K U V i t
  exact with_empty_boundary (Site.Cross.lift h _ i (t.resolve_right fun e => e.1))

theorem Tests.kan {c : Prop} (g : Tests A S c) (x : C.Obj) : KanFibration (A.proj x) := by
  intro K U V i t a b e
  have k := g.fill (bottom (yo x)) (fun _ w => False.elim w) i (.inl t)
  obtain ⟨p,u,v,_⟩ := k a ⟨fun _ w => False.elim w,fun _ _ w => False.elim w⟩ b e
    (fun _ w => False.elim w) (Label.ext fun _ w => False.elim w)
  exact ⟨p,u,v⟩

theorem Good.kan (g : Good A S) (x : C.Obj) : KanFibration (A.proj x) := g.tests.kan x

end
end Boundary
end Positive
end WeakUnits.Theta
