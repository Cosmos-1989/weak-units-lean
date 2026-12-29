module
public import WeakUnits.TrivializeOverSimplex
public import WeakUnits.BinarySpaces
public import WeakUnits.FunctionHomotopy
public import WeakUnits.EndKan

@[expose] public section

/-! # An injective model for a constant family over a horizontal simplicial set -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

def constant (K : Simp) (m : Nat) : Map K ((box K).obj m) where
  app x := ⟨fun t => K.act t.2 x,fun u t => (K.comp u t.2 x).symm⟩
  natural u x := Map.ext fun t => K.comp t.2 u x

def atZero (K : Simp) : SimpIso K ((box K).obj 0) where
  to := constant K 0
  inv :=
    { app := fun f => f.app (Arrow.drop _,Arrow.ident _)
      natural := fun u f => f.natural u (Arrow.drop _,Arrow.ident _) }
  left x := K.ident x
  right f := by
    apply Map.ext
    intro m t
    have e : t.1 = Arrow.drop m := Arrow.ext fun i h => Nat.eq_zero_of_le_zero (t.1.bound i h)
    exact (f.natural t.2 (Arrow.drop _,Arrow.ident _)).symm.trans
      (congrArg f.app (Prod.ext e.symm rfl))

theorem constant_equiv (K : Simp) (m : Nat) : HEquiv (constant K m) :=
  HEquiv.cancel_right (Functions.equiv (vertex_equiv (n := m) 0) K) (HEquiv.of_iso (atZero K))

abbrev cofree (A K : Simp) := (base A).prod (box K)

def expand (A K : Simp) : Transform (panel A K) (cofree A K) where
  val m :=
    { app := fun t => (t.1,(constant K m).app t.2)
      natural := fun u t => Prod.ext rfl ((constant K m).natural u t.2) }
  natural _ _ := rfl

theorem expand_equiv (A : Simp) (h : KanObject K) (m : Nat) : HEquiv ((expand A K).val m) :=
  ((HEquiv.of_iso (splitCopies (A.obj m) K)).comp
    (Families.add_equiv (E := fun _ : A.obj m => K) (F := fun _ => (box K).obj m)
      (fun _ => constant_equiv K m) (fun _ => h) (fun _ => Functions.object h))).comp
      (.of_iso (splitCopies (A.obj m) ((box K).obj m)).symm)

theorem cofree_fibrant (A : Simp) (h : KanObject K) : InjectiveFibrant (cofree A K) := by
  intro U V i m w a
  obtain ⟨b,e⟩ := base_fibrant A i m w (a.thenMap (Pre.fst _ _))
  obtain ⟨c,d⟩ := injective_box h i m w (a.thenMap (Pre.snd _ _))
  exact ⟨b.pair c,Transform.ext fun _ _ x =>
    Prod.ext (SmallObject.apply_eq e x) (SmallObject.apply_eq d x)⟩

end Total
end
end WeakUnits.Theta.Bisimplex
