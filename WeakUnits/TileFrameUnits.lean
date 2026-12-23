module
public import WeakUnits.TileFixedFactor

@[expose] public section

/-! # Admissible units on the invertible part of a strict frame -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}

structure Units (T : Frame) where
  good : ∀ p, (T.hom p p).Obj → Prop
  existsAt : ∀ p, ∃ u, good p u
  move : ∀ {p} {u v : (T.hom p p).Obj}, Iso (T.hom p p) u v → good p u → good p v
  reduce : ∀ {p u}, good p u → Nonempty (Iso (T.hom p p) (T.vert.obj u u) u)
  tensor : ∀ {p q u v}, good p u → good q v → good (T.prod p q) (T.hor.obj u v)
  left : ∀ {p u}, good p u → ∀ q, FullOn ((T.vert (c := q)).left u)
  right : ∀ {p u}, good p u → ∀ q, FullOn ((T.vert (a := q)).right u)

namespace Units
variable (L : T.Laws) (I : Units T) {x : T.Obj} {i : (T.hom x x).Obj}

def mark (I : Units T) (a : T.Box) := ∃ x, ∃ i : (T.hom x x).Obj, I.good x i ∧ a = point i

theorem regular (k : I.good x i) : Regular (G := grid L) (point i) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro a b u z sa sb w
    let F := (T.vert (c := a.tgt)).left i
    refine fully L (fun a => (point i).v a) (p := x) (q := a.tgt) (r := x) (s := a.tgt)
      F.obj (fun f => f.map F) (Box.blank_v _ _ _) (fun a => v_point i) (fun f => Box.v_node _ _)
      (I.left k _).iso u z sa rfl sb w.symm
  intro a b u z sa sb w
  let F := (T.vert (a := a.src)).right i
  exact fully L (fun a => a.v (point i)) (p := a.src) (q := x) (r := a.src) (s := x)
    F.obj (fun f => f.map F) (Box.v_blank _ _ _) (fun a => v_point a) (fun f => Box.v_node _ _)
    (I.right k _).iso u z rfl sa w.symm sb

theorem multiplication (k : I.good x i) :
    ∃ m, UnitData (G := grid L) (point i) m := by
  obtain ⟨m⟩ := I.reduce k
  refine ⟨Box.node m,I.regular L k,?_⟩
  change Link (G := grid L) _ ((point i).v (point i)) _
  rw [v_point]
  exact ⟨rfl,rfl⟩

def domain (L : T.Laws) (I : Units T) : Domain (grid L) where
  marked := mark I
  regular := by
    rintro _ ⟨_,_,k,rfl⟩
    exact I.regular L k
  tensor := by
    rintro _ _ ⟨p,u,g,rfl⟩ ⟨q,v,h,rfl⟩
    exact ⟨_,_,I.tensor g h,h_point u v⟩
  existsAt x := by
    obtain ⟨i,k⟩ := I.existsAt x
    obtain ⟨m,w⟩ := I.multiplication L k
    exact ⟨point i,m,rfl,⟨x,i,k,rfl⟩,w.reduce⟩
end Units

end Frame

end
end WeakUnits.Tiles
