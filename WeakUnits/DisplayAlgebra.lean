module
public import WeakUnits.WalkDisplay

@[expose] public section

/-! # Strict operations on families of values on walks -/
namespace WeakUnits.Rewriting.Display
variable {E : Type} {G : Incidence E} {A : Algebra E} {D : Display G A}

namespace Family
variable {a b c d : D.Family} {x y z : G.Obj}

theorem joined (h : A.dst a.base = A.src b.base) (u : G.Walk x (A.src a.base) y) :
    G.Walk x (A.src (a.seq b).base) y := by rw [base_seq h,A.src_seq h]; exact u

theorem identity {l : List E} (D : Display G A) (u : G.Walk x l y) :
    G.Walk x (A.src (unit D l).base) y := (A.src_id l).symm ▸ u

theorem left (a : D.Family) : (unit D (A.src a.base)).seq a = a := by
  have e : A.dst (unit D (A.src a.base)).base = A.src a.base := A.dst_id _
  apply ext ((base_seq e).trans (A.left _))
  intro x y w u
  rw [seq_get e w (identity D u) u]
  exact D.left (a.ok u)

theorem right (a : D.Family) : a.seq (unit D (A.dst a.base)) = a := by
  have e : A.dst a.base = A.src (unit D (A.dst a.base)).base := (A.src_id _).symm
  apply ext ((base_seq e).trans (A.right _))
  intro x y w u
  rw [seq_get e w u (advance e u)]
  exact D.right (a.ok u)

theorem assoc (h : A.dst a.base = A.src b.base) (k : A.dst b.base = A.src c.base) :
    (a.seq b).seq c = a.seq (b.seq c) := by
  have g : A.dst (a.seq b).base = A.src c.base := by rw [base_seq h,A.dst_seq h,k]
  have f : A.dst a.base = A.src (b.seq c).base := by rw [base_seq k,A.src_seq k,h]
  apply ext (by rw [base_seq g,base_seq f,base_seq h,base_seq k,A.assoc h k])
  intro x y w v
  have u : G.Walk x (A.src a.base) y := by rw [base_seq f,A.src_seq f] at v; exact v
  have m := advance h u
  have n := advance k m
  rw [seq_get g w (joined h u) n,seq_get f v u (joined k m),seq_get h _ u m,seq_get k _ m n]
  exact D.assoc (a.ok u) (b.ok m) (c.ok n) h k

theorem tensor_id (D : Display G A) (l k : List E) :
    (unit D l).tensor (unit D k) = unit D (l ++ k) := by
  apply ext (A.tensor_id _ _)
  intro x y w v
  have h : G.Walk x (l ++ k) y := by
    change G.Walk x (A.src (A.id (l ++ k))) y at v
    rwa [A.src_id] at v
  obtain ⟨i,u,t⟩ := h.split
  rw [tensor_get w (identity D u) (identity D t)]
  exact D.tensor_id u t

theorem start (a : D.Family) : (unit D []).tensor a = a := by
  apply ext (A.start _)
  intro x y w v
  rw [tensor_get w (identity D (.nil _)) v]
  exact D.start (a.ok v)

theorem stop (a : D.Family) : a.tensor (unit D []) = a := by
  apply ext (A.stop _)
  intro x y w v
  rw [tensor_get w v (identity D (.nil _))]
  exact D.stop (a.ok v)

theorem horizontal (a b c : D.Family) : (a.tensor b).tensor c = a.tensor (b.tensor c) := by
  apply ext (A.horizontal _ _ _)
  intro x y w v
  obtain ⟨k,u,t⟩ := middle (a.tensor b) c w
  obtain ⟨j,r,s⟩ := middle a b u
  rw [tensor_get w u t,tensor_get v r (both b c s t),tensor_get u r s,tensor_get _ s t]
  exact D.horizontal (a.ok r) (b.ok s) (c.ok t)

theorem interchange (h : A.dst a.base = A.src b.base) (k : A.dst c.base = A.src d.base) :
    (a.seq b).tensor (c.seq d) = (a.tensor c).seq (b.tensor d) := by
  have e : A.dst (a.tensor c).base = A.src (b.tensor d).base := by
    change A.dst (A.tensor _ _) = A.src (A.tensor _ _)
    rw [A.dst_tensor,A.src_tensor,h,k]
  apply ext (by
    rw [base_seq e]
    change A.tensor (a.seq b).base (c.seq d).base = _
    rw [base_seq h,base_seq k]; exact A.interchange h k)
  intro x y w v
  have u : G.Walk x (A.src (a.tensor c).base) y := by
    rw [base_seq e,A.src_seq e] at v
    exact v
  obtain ⟨i,r,s⟩ := middle a c u
  have m := advance h r
  have n := advance k s
  rw [seq_get e v u (both b d m n),tensor_get w (joined h r) (joined k s),
    seq_get h _ r m,seq_get k _ s n,tensor_get u r s,tensor_get _ m n]
  exact D.interchange (a.ok r) (b.ok m) (c.ok s) (d.ok n) h k
end Family

noncomputable def algebra (D : Display G A) : Algebra E where
  hom := D.Family
  src a := A.src a.base
  dst a := A.dst a.base
  id := Family.unit D
  seq := Family.seq
  tensor := Family.tensor
  src_id := A.src_id
  dst_id := A.dst_id
  src_seq := by intro a b h; rw [Family.base_seq h,A.src_seq h]
  dst_seq := by intro a b h; rw [Family.base_seq h,A.dst_seq h]
  left := Family.left
  right := Family.right
  assoc := Family.assoc
  src_tensor _ _ := A.src_tensor _ _
  dst_tensor _ _ := A.dst_tensor _ _
  tensor_id := Family.tensor_id D
  start := Family.start
  stop := Family.stop
  horizontal := Family.horizontal
  interchange := Family.interchange

noncomputable def forget (D : Display G A) : Algebra.Hom D.algebra A where
  app := Family.base
  src _ := rfl
  dst _ := rfl
  unit _ := rfl
  seq _ _ h := Family.base_seq h
  tensor _ _ := rfl

end WeakUnits.Rewriting.Display
