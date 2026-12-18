module
public import WeakUnits.NativeAssembly

@[expose] public section

/-! # Independence of the positive nerve from its unital ambient presentation -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

namespace Image
variable {F : Family S (n+1)} {A : Layer S}
    {N : System A.next (site n)} {M : Mark F A} {G : Grids M.inside} (u : Image N G)
    {x y : (theta n).Obj} {X Y : Shape (theta n)} {l m k : Nat}

open Interval.Enriched
variable (h : d < 4) (r : String N a X) (v : Pick x X)

theorem single (j : Fin X.len) (e : {f : (theta n).hom x (X.slot j) // (site n).has f})
    (t : v j = e.val) :
    (u.out (r.entry j e)).val =
      entry (K := F.nerve a) (u.join r) v _ _ (Nat.le_succ j.val) j.isLt := by
  refine (congrArg Subtype.val (u.natural e.val e.property (r.cell j))).trans ?_
  erw [entry_edge,Strip.on_edge,t]
  exact congrArg ((homs (C := theta n) (F.nerve a)).res e.val) (u.column r j).symm

theorem join_high {r s t : A.X a} (v : (M.inside.nerve (bd r s)).obj x)
    (w : (M.inside.nerve (bd s t)).obj x) :
    (M.inside.act (high h r s t) v w).val = product (F.spine_at a) (x := x) v.val w.val :=
  (F.graph (x := x) (M.face.joint (high h r s t)) v w).2 rfl rfl rfl

theorem interval (t : l < m) (w : m ≤ X.len) (e : String.Pick (site n) X x l m)
    (c : ∀ j i k, v j = (e j i k).val) :
    (u.out (r.read h _ _ t w e)).val =
      entry (K := F.nerve a) (u.join r) v _ _ (Nat.le_of_lt t) w := by
  induction t with
  | refl =>
    rw [String.singleton]
    exact u.single r v ⟨l,w⟩ _ (c _ _ _)
  | @step j z ih =>
    erw [String.snoc _ _ z,u.mul]
    erw [join_high h]
    refine (both (product (F.spine_at a))
      (ih (Nat.le_of_lt w) (e.clip (Nat.le_refl _) (Nat.le_succ _))
        (fun k i t => c _ i (Nat.lt_succ_of_lt t)))
      (u.single r v ⟨j,w⟩ _ (c _ _ _))).trans ?_
    exact entry_product (F.spine_at a) (u.join r) v _ _ _ _ _ _

theorem join_pull (g : Theta.Hom Y X) (p : (site n).step.has g) :
    u.join (r.along h g p) = (F.nerve a).res g (u.join r) := by
  apply (F.spine_at a).one
  apply Strip.ext
  · intro j b
    exact (u.vertex _ j b).trans (((F.nerve a).comp (Strings.vertex Y j b) g (u.join r)).trans
      ((congrArg (fun f => (F.nerve a).res f _) (vertex_mul g j b)).trans
        (u.vertex r _ _))).symm
  intro j
  let L := category (F.spine_at a) (Collapse.thetaClosed n).connected
  exact (u.column _ j).trans ((u.interval h r (L.pick g j) (p.1.step j) (g.outer.bound _ j.isLt)
    (String.picked g p j) (fun k s t => L.picked g (i := j) ⟨s,t⟩)).trans
      (((F.nerve a).comp (Strings.column Y j) g (u.join r)).trans
        (congrArg (fun f => (F.nerve a).res f _) (column_mul L g j))).symm)

def step (h : d < 4) : Image (extend h N) (M.select G h) where
  out t := u.join t
  inj := by
    intro a x r s e
    exact (u.decode_encode r).symm.trans ((congrArg u.decode (Mark.Grid.injective M G e)).trans
      (u.decode_encode s))
  good r := (u.encode r).valid M G h
  onto := by
    intro a x t ht
    obtain ⟨p,hp,_⟩ := (M.grid_formula G h a x t).mp ht
    exact ⟨u.decode p,(congrArg (Mark.Grid.label M G) (u.encode_decode p)).trans hp⟩
  natural g p t := u.join_pull h t g p
  mul p r s := u.join_mul p r s

end Image
end Native
end
end WeakUnits.Cells
