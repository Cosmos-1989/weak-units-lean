module
public import WeakUnits.NativeIntervals

@[expose] public section

/-! # The action of positive wreath operators without unit operations -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

variable {N : System A.next W} {M : System A'.next W} {h : d < directions}

namespace String
variable {l m u : Nat}

theorem pairEq {L R O : Type} (op : L → R → O) {a b : L} {u v : R} (e : a = b) (p : u = v) :
    op a u = op b v := by rw [e,p]

def picked (g : Theta.Hom X Y) (p : W.step.has g) (j : Fin X.len) :
    Pick W Y (X.slot j) (g.outer.atV j.val (Nat.le_of_lt j.isLt))
      (g.outer.atV (j.val+1) j.isLt) :=
  fun k e u => ⟨g.inner j k ⟨e,u⟩,p.2 _ _ _⟩

variable (h : d < directions)
def along (g : Theta.Hom X Y) (p : W.step.has g) (r : String N a Y) : String N a X where
  node k hk := r.node _ (g.outer.bound k hk)
  cell j := r.read h _ _ (p.1.step j) (g.outer.bound _ j.isLt) (picked g p j)

theorem along_unit (r : String N a X) : r.along h _ (W.step.unit X) = r := by
  refine ext (fun _ _ => rfl) ?_
  intro j
  apply heq_of_eq
  change r.read h j.val (j.val+1) (Nat.lt_succ_self _) j.isLt (picked _ (W.step.unit X) j) = r.cell j
  exact (r.singleton h j.isLt (picked _ (W.step.unit X) j)).trans (N.unit (r.cell j))

theorem pull_entry (r : String N a X) (k : Fin X.len) (f : J.hom x y) (t : W.has f)
    (e : {p : J.hom y (X.slot k) // W.has p}) (v : {p : J.hom x (X.slot k) // W.has p})
    (u : v.val = J.mul f e.val) :
    (N.pull f t).val _ (r.entry k e) = r.entry k v := by
  cases v with
  | mk v w =>
    dsimp only at u
    cases u
    exact N.comp _ _ _ _ _

theorem pull_read (r : String N a X) (f : J.hom x y) (t : W.has f)
    (s : l < u) (w : u ≤ X.len) (e : Pick W X y l u) (v : Pick W X x l u)
    (b : ∀ k i j, (v k i j).val = J.mul f (e k i j).val) :
    (N.pull f t).val _ (r.read h l u s w e) = r.read h l u s w v := by
  induction s with
  | refl =>
    rw [singleton,singleton]
    exact pull_entry r ⟨l,w⟩ f t _ _ (b ⟨l,w⟩ _ _)
  | @step j z ih =>
    rw [snoc _ _ z,snoc _ _ z]
    refine ((N.pull f t).mult _ _ _).trans ?_
    exact pairEq ((N.atShape x).op (high h _ _ _))
      (ih (Nat.le_of_lt w) (e.clip (Nat.le_refl _) (Nat.le_succ j))
        (v.clip (Nat.le_refl _) (Nat.le_succ j)) (fun _ _ _ => b _ _ _))
      (pull_entry r ⟨j,w⟩ f t _ _ (b ⟨j,w⟩ _ _))

end String
end Native
end
end WeakUnits.Cells
