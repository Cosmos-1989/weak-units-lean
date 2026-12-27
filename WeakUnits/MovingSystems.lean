module
public import WeakUnits.SlotTransformations
public import WeakUnits.NativeMorphism

@[expose] public section

/-! # Products and word restriction with a change of indexing category -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open PureSite Thicken
variable {J L : Cat} {W : Wide J} {Z : Wide L} {F G : Theta.Fun J L} {f : FaceMap S T}
    {A' : Layer T} {X Y : Shape J} {x y : J.Obj}

/-- A strict map into a diagram evaluated at other shapes. Both operators
    must be positive since the products are nonunital. -/
structure Moving (F : Theta.Fun J L) (f : FaceMap S T) (N : System S W) (M : System T Z) where
  atShape : ∀ x, Step f (N.atShape x) (M.atShape (F.obj x))
  natural : ∀ {x y a} (g : J.hom x y) (s : W.has g) (t : Z.has (F.map g)) (v : (N.atShape y).X a),
    (atShape x).val a ((N.pull g s).val a v) =
      (M.pull (F.map g) t).val (f.map a) ((atShape y).val a v)

namespace Moving
variable {N : System A.next W} {M : System A'.next Z}
    {p : Step f A A'} (q : Moving F p.next N M)

open Native.String

def row (r : String N a X) : String M (f.map a) (F.onShape X) where
  node k hk := p.val a (r.node k hk)
  cell j := (q.atShape _).val _ (r.cell j)

def layerMap (X : Shape J) : Step f (layer N X) (layer M (F.onShape X)) where
  val _ := row q
  mult := by
    intro i a b c t r s
    refine String.ext (fun k hk => p.mult t (r.node k hk) (s.node k hk)) ?_
    intro j
    exact mul_heq (q.atShape _) (low t _ _ _ _) (low (f.joint t) _ _ _ _) (r.cell j) (s.cell j)

variable {l u : Nat} (h : d < 4) (r : String N a X)

theorem entry_eq (k : Fin X.len) (e : {g : J.hom x (X.slot k) // W.has g})
    (e' : {g : L.hom (F.obj x) (F.obj (X.slot k)) // Z.has g}) (w : e'.val = F.map e.val) :
    (q.atShape _).val _ (r.entry k e) = (row q r).entry k e' := by
  obtain ⟨g,t⟩ := e'
  change g = _ at w
  subst g
  exact q.natural _ _ _ _

theorem read_eq (t : l < u) (w : u ≤ X.len) (e : Pick W X x l u)
    (e' : Pick Z (F.onShape X) (F.obj x) l u)
    (v : ∀ k i j, (e' k i j).val = F.map (e k i j).val) :
    (q.atShape _).val _ (r.read h l u t w e) = (row q r).read h l u t w e' := by
  induction t with
  | refl =>
    erw [singleton,singleton]
    exact entry_eq q r ⟨l,w⟩ _ _ (v _ (Nat.le_refl _) (Nat.lt_succ_self _))
  | @step j z ih =>
    erw [snoc _ _ z,snoc _ _ z]
    refine ((q.atShape _).mult _ _ _).trans ?_
    exact pairEq ((M.atShape (F.obj x)).op (high h _ _ _))
      (ih (Nat.le_of_lt w) (e.clip (Nat.le_refl l) (Nat.le_succ j))
        (e'.clip (Nat.le_refl l) (Nat.le_succ j)) (fun _ _ _ => v _ _ _))
      (entry_eq q r ⟨j,w⟩ _ _ (v ⟨j,w⟩ (Nat.le_of_lt z) (Nat.lt_succ_self j)))

def step (h : d < 4) : Moving F.slots f (extend h N) (extend h M) where
  atShape := layerMap q
  natural := by
    intro X Y a g s t r
    refine String.ext (fun _ _ => rfl) ?_
    exact fun j => heq_of_eq (read_eq q h r (s.1.step j) (Theta.Hom.outer g |>.bound _ j.isLt)
      (picked g s j) (picked (F.onHom g) t j) (fun _ _ _ => rfl))

end Moving

end Native
end
end WeakUnits.Cells
