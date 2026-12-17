module
public import WeakUnits.WalkDisplayThree

@[expose] public section

/-! # Strict top composition on values over legal walks -/
namespace WeakUnits.Rewriting.Display3
open Display Axis
variable {P : Rules} {G : Incidence P.Edge} {Z : Three P} {D : Display3 G Z}
    {a b c d : D.Fam} {x y z : G.Obj}

theorem source (h : D.dst a = D.src b) : D.src (D.seq a b) = D.src a :=
  (congrArg Cell3.src (base_top h)).trans (Cell3.src_seq h)

theorem target (h : D.dst a = D.src b) : D.dst (D.seq a b) = D.dst b :=
  (congrArg Cell3.dst (base_top h)).trans (Cell3.dst_seq h)

theorem composable (h : D.dst a = D.src b) (v : G.Walk x (D.src a).src y) :
    G.Walk x (D.src (D.seq a b)).src y := by rw [source h]; exact v

theorem left_id (D : Display3 G Z) (a : D.Fam) : D.seq (D.idle (D.src a)) a = a := by
  have h : D.dst (D.idle (D.src a)) = D.src a := rfl
  apply Family.ext ((base_top h).trans (Cell3.left _))
  intro i j w u
  rw [seq_get h w u u]
  exact D.left (a.ok u)

theorem right_id (D : Display3 G Z) (a : D.Fam) : D.seq a (D.idle (D.dst a)) = a := by
  have h : D.dst a = D.src (D.idle (D.dst a)) := rfl
  apply Family.ext ((base_top h).trans (Cell3.right _))
  intro i j w u
  rw [seq_get h w u (next h u)]
  exact D.right (a.ok u)

theorem associate (h : D.dst a = D.src b) (k : D.dst b = D.src c) :
    D.seq (D.seq a b) c = D.seq a (D.seq b c) := by
  have g := (target h).trans k
  have f := h.trans (source k).symm
  have eq : D.base (D.seq (D.seq a b) c) = D.base (D.seq a (D.seq b c)) := by
    rw [base_top g,base_top f,base_top h,base_top k]
    exact Cell3.assoc h k
  apply Family.ext eq
  intro i j w v
  have u : G.Walk i (D.src a).src j := by
    change G.Walk i (D.src (D.seq a (D.seq b c))).src j at v
    rwa [source f] at v
  have m := next h u
  have n := next k m
  rw [seq_get g w (composable h u) n,seq_get f v u (composable k m),seq_get h _ u m,seq_get k _ m n]
  exact D.assoc (a.ok u) (b.ok m) (c.ok n) h k

theorem horizontal_swap (h : D.dst a = D.src b) (k : D.dst c = D.src d) :
    (D.seq a b).tensor (D.seq c d) = D.seq (a.tensor c) (b.tensor d) := by
  have e : D.dst (a.tensor c) = D.src (b.tensor d) := by
    change (horizontal.lower (D.base a) (D.base c)).dst = (horizontal.lower (D.base b) (D.base d)).src
    rw [dst_lower (hfit _ _),src_lower (hfit _ _)]
    exact congr (congrArg horizontal.prod h) k
  have eq : D.base ((D.seq a b).tensor (D.seq c d)) = D.base (D.seq (a.tensor c) (b.tensor d)) := by
    rw [base_top e]
    change horizontal.lower (D.base (D.seq a b)) (D.base (D.seq c d)) = _
    rw [base_top h,base_top k]
    exact Axis.interchange (hfit (D.base a) (D.base c)) h k
  apply Family.ext eq
  intro i j w v
  have r : G.Walk i (D.src (a.tensor c)).src j := by
    change G.Walk i (D.src (D.seq (a.tensor c) (b.tensor d))).src j at v
    rwa [source e] at v
  obtain ⟨m,s,t⟩ := Family.middle a c r
  have u := next h s
  have z := next k t
  rw [seq_get e v r (Family.both b d u z),Family.tensor_get w (composable h s) (composable k t),
    seq_get h _ s u,seq_get k _ t z,Family.tensor_get r s t,Family.tensor_get _ u z]
  exact D.inter_h (a.ok s) (b.ok u) (c.ok t) (d.ok z) h k

theorem vertical_swap (h : D.dst a = D.src b) (k : D.dst c = D.src d)
    (g : (D.src a).dst = (D.src c).src) :
    (D.seq a b).seq (D.seq c d) = D.seq (a.seq c) (b.seq d) := by
  have n : (D.src b).dst = (D.src d).src := by
    rw [← h,← k,← (D.base a).parallel.2,← (D.base c).parallel.1]; exact g
  have m : (D.src (D.seq a b)).dst = (D.src (D.seq c d)).src := by rw [source h,source k,g]
  have l : (a.seq c).base = vertical.lower (D.base a) (D.base c) :=
    Family.base_seq (a := a) (b := c) g
  have r : (b.seq d).base = vertical.lower (D.base b) (D.base d) :=
    Family.base_seq (a := b) (b := d) n
  have e : D.dst (a.seq c) = D.src (b.seq d) := by
    change Cell3.dst (a.seq c).base = Cell3.src (b.seq d).base
    rw [l,r,dst_lower (d := vertical) g,src_lower (d := vertical) n]
    exact congr (congrArg vertical.prod h) k
  have eq : D.base ((D.seq a b).seq (D.seq c d)) = D.base (D.seq (a.seq c) (b.seq d)) := by
    rw [base_top e]
    have f : D.base ((D.seq a b).seq (D.seq c d)) =
        vertical.lower (D.base (D.seq a b)) (D.base (D.seq c d)) :=
      Family.base_seq (a := D.seq a b) (b := D.seq c d) m
    rw [f,base_top h,base_top k]
    change _ = Cell3.seq (a.seq c).base (b.seq d).base
    rw [l,r]
    exact Axis.interchange (d := vertical) g h k
  apply Family.ext eq
  intro i j w v
  have u : G.Walk i (D.src a).src j := by
    have v' : G.Walk i (D.src (a.seq c)).src j := by
      change G.Walk i (D.src (D.seq (a.seq c) (b.seq d))).src j at v
      rwa [source e] at v
    change G.Walk i (Cell3.src (a.seq c).base).src j at v'
    rw [l,src_lower (d := vertical) g] at v'
    change G.Walk i ((D.src a).seq (D.src c)).src j at v'
    rwa [Cell.src_seq g] at v'
  have t := Family.advance (a := a) (b := c) g u
  have f := next h u
  have p := next k t
  rw [seq_get e v (Family.joined (a := a) (b := c) g u) (Family.joined (a := b) (b := d) n f),
    Family.seq_get (a := D.seq a b) (b := D.seq c d) m w (composable h u) (composable k t),
    seq_get h _ u f,seq_get k _ t p,Family.seq_get (a := a) (b := c) g _ u t,
    Family.seq_get (a := b) (b := d) n _ f p]
  exact D.inter_v (a.ok u) (b.ok f) (c.ok t) (d.ok p) h k g

end WeakUnits.Rewriting.Display3
