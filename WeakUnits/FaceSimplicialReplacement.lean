module
public import WeakUnits.LeastProperSupport

@[expose] public section

/-! # First-vertex simplicial replacement over the proper faces -/
namespace WeakUnits.Theta.Support
open Site Ordinary Bar
open Pasting (Simp Map Arrow)
noncomputable section
namespace Boundary
variable {C : Cat} {S : Support C} {x y z : C.Obj}

variable (D : Cover S z) {n m : Nat}

def pull (f : C.hom x y) : Ordinary.Fun (elements D y) (elements D x) where
  obj t := ⟨t.1,C.mul f t.2.val,(D.piece _).stable f t.2.property⟩
  map := by
    intro a b d
    refine ⟨d.val,Subtype.ext ?_⟩
    exact (C.assoc _ _ _).trans (congrArg (C.mul f) (congrArg Subtype.val d.property))
  one _ := Subtype.ext rfl
  mul _ _ := Subtype.ext rfl

theorem pull_unit (x : C.Obj) : pull D (C.unit x) = Bar.ident (elements D x) := by
  have h (t : (elements D x).Obj) : (pull D (C.unit x)).obj t = t :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (C.left t.2.val)))
  exact Bar.fun_ext h (fun a b _ => (diagram D x).across (h a) (h b) _ _ HEq.rfl)

theorem pull_mul {t : C.Obj} (f : C.hom x y) (g : C.hom y t) :
    Bar.seq (pull D g) (pull D f) = pull D (C.mul f g) := by
  have h (p : (elements D t).Obj) :
      (pull D f).obj ((pull D g).obj p) = (pull D (C.mul f g)).obj p :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (C.assoc f g p.2.val).symm))
  exact Bar.fun_ext h (fun a b _ => (diagram D x).across (h a) (h b) _ _ HEq.rfl)

def hocolim : Pre C where
  obj x := (levels D x).diag
  act f := ⟨fun p => p.post (pull D f),fun _ _ => rfl⟩
  ident := by
    intro x n p
    change Bar.String.post _ (pull D (C.unit x)) = p
    rw [pull_unit]
    rfl
  comp := by
    intro x y t n f g p
    change Bar.String.post p (Bar.seq (pull D g) (pull D f)) = p.post (pull D (C.mul f g))
    exact congrArg (fun u => Bar.String.post (J := elements D t) (n := n) p u)
      (pull_mul D f g)

def augmentation : Transform (hocolim D) D.total.asPre.const where
  val x := (labels D x).project
  natural f _ := Subtype.ext (C.assoc f _ _)

def fromString (p : Bar.String (faces S z) n) (a : (diagram D x).obj p.first) :
    ((hocolim D).obj x).obj n := (diagram D x).lift p a

/-- Every simplex consists of a chain of faces and a section on its first face. -/
theorem decomposition (p : Bar.String (elements D x) n) :
    fromString D (p.post (diagram D x).forget) p.first.2 = p :=
  (diagram D x).recover p

theorem decoded (p : Bar.String (faces S z) n) (a : (diagram D x).obj p.first) :
    Bar.String.post (fromString D p a) (diagram D x).forget = p ∧
      (Bar.String.first (fromString D p a)).2 = a :=
  ⟨rfl,(diagram D x).first p a⟩

theorem operator (p : Bar.String (faces S z) n) (a : (diagram D x).obj p.first)
    (u : Arrow m n) :
    fromString D (p.res u) ((diagram D x).act (p.front u) a) =
      ((hocolim D).obj x).act u (fromString D p a) :=
  (diagram D x).lift_res p a u

theorem into {T : Pre C} (k : InjectiveFibrant T) :
    Pasting.HEquiv ((augmentation D).into T) :=
  Positive.Entire.into_equiv (fun x => Pasting.HEquiv.of_contract (contract D x)) k

end Boundary
end
end WeakUnits.Theta.Support
