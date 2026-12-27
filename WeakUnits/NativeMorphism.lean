module
public import WeakUnits.NativeSystem

@[expose] public section

/-! # Action of strict maps on positive diagrams and their restrictions -/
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

variable {p : Step f A A'} (q : Map p.next N M)

def map (r : String N a X) : String M (f.map a) X where
  node k hk := p.val a (r.node k hk)
  cell j := (q.atShape _).val _ (r.cell j)

theorem mul_heq {G : Layer S} {H : Layer T} (k : Step f G H)
    {v : C} (t : S.P i a b c) (u : T.P i (f.map a) (f.map b) v) (r : G.X a) (s : G.X b) :
    HEq (k.val _ (G.op t r s)) (H.op u (k.val _ r) (k.val _ s)) := by
  cases T.unique (f.joint t) u
  exact heq_of_eq (k.mult t _ _)

def mapStep (X : Shape J) : Step f (layer N X) (layer M X) where
  val _ := map q
  mult := by
    intro i a b c t r s
    refine ext (fun k hk => p.mult t (r.node k hk) (s.node k hk)) ?_
    intro j
    exact mul_heq (q.atShape _) (low t _ _ _ _) (low (f.joint t) _ _ _ _) (r.cell j) (s.cell j)

variable (h : d < directions) (r : String N a X)
theorem read_map (t : l < u) (w : u ≤ X.len) (e : Pick W X x l u) :
    (q.atShape _).val _ (r.read h l u t w e) = (map q r).read h l u t w e := by
  induction t with
  | refl =>
    rw [singleton,singleton]
    exact q.natural _ _ (r.cell ⟨l,w⟩)
  | @step j z ih =>
    rw [snoc _ _ z,snoc _ _ z]
    refine ((q.atShape _).mult _ _ _).trans ?_
    exact pairEq ((M.atShape x).op (high h _ _ _))
      (ih (Nat.le_of_lt w) (e.clip (Nat.le_refl l) (Nat.le_succ j)))
      (q.natural _ _ (r.cell ⟨j,w⟩))

def extendMap (h : d < directions) : Map f (extend h N) (extend h M) where
  atShape X := mapStep q X
  natural := by
    intro X Y a g t r
    refine ext (fun _ _ => rfl) ?_
    exact fun j => heq_of_eq (read_map q h r (t.1.step j) (Theta.Hom.outer g |>.bound _ j.isLt)
      (picked g t j))


end String
end Native
end
end WeakUnits.Cells
