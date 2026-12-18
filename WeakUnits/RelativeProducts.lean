module
public import WeakUnits.CompleteTransfer

@[expose] public section

/-! # Products of relative diagrams with a shared parameter space -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (KanFibration KanObject TrivialFibration HEquiv Sub)
variable {I : Type} {R : I → Simp} {T : I → Pre C} {A : Boundary (restrict W X) Z}
    {B : ∀ i, Boundary (restrict W (T i)) (R i)} {S : Support C}

/-- A presentation of each value of an indexed pullback by its base and projections. -/
structure Pack (A : Boundary (restrict W X) Z)
    (B : ∀ i, Boundary (restrict W (T i)) (R i)) where
  proj : ∀ i, Transform X (T i)
  key : ∀ i, Map Z (R i)
  fixed : ∀ {x y n} (f : C.hom x y) (t : (X.obj y).obj n),
    (A.proj x).app ((X.act f).app t) = (A.proj y).app t
  over : ∀ (i : I) {x n} (t : (X.obj x).obj n),
    ((B i).proj x).app (((proj i).val x).app t) = (key i).app ((A.proj x).app t)
  ext : ∀ {x n} {s t : (X.obj x).obj n}, (A.proj x).app s = (A.proj x).app t →
    (∀ i, ((proj i).val x).app s = ((proj i).val x).app t) → s = t
  assemble : ∀ {x n} (z : Z.obj n) (t : ∀ i, ((T i).obj x).obj n),
    (∀ i, ((B i).proj x).app (t i) = (key i).app z) →
    ∃ a : (X.obj x).obj n, (A.proj x).app a = z ∧ ∀ i, ((proj i).val x).app a = t i

namespace Pack
variable (p : Pack A B)

theorem sections_over {U : Sub K} (z : PartialMap U Z)
    (t : ∀ i, PartialMap U ((T i).obj x))
    (h : ∀ i, (t i).post ((B i).proj x) = z.post (p.key i)) :
    ∃ a : PartialMap U (X.obj x), a.post (A.proj x) = z ∧
      ∀ i, a.post ((p.proj i).val x) = t i := by
  have m {n} (s : K.obj n) (b : U.has s) :=
    p.assemble (x := x) (z.val s b) (fun i => (t i).val s b)
      (fun i => Pasting.val_eq (h i) s b)
  let a : PartialMap U (X.obj x) :=
    ⟨fun s b => (m s b).choose,by
      intro n k u s b
      apply p.ext
      · exact (m _ _).choose_spec.1.trans ((z.natural u s b).trans
          (((A.proj x).natural u _).trans (congrArg (Z.act u) (m s b).choose_spec.1)).symm)
      exact fun i => ((m _ _).choose_spec.2 i).trans (((t i).natural u s b).trans
        ((((p.proj i).val x).natural u _).trans
          (congrArg (((T i).obj x).act u) ((m s b).choose_spec.2 i))).symm)⟩
  exact ⟨a,PartialMap.ext fun s b => (m s b).choose_spec.1,
    fun i => PartialMap.ext fun s b => (m s b).choose_spec.2 i⟩

end Pack
end
end Boundary
end Positive
end WeakUnits.Theta
