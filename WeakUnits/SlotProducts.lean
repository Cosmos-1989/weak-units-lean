module
public import WeakUnits.Segments

@[expose] public section

/-! # The two lower products and their left and right slots -/
namespace WeakUnits.Rewriting

inductive Axis where
  | horizontal
  | vertical
  deriving DecidableEq

variable {P : Rules} {Z : Three P} {I J : Type} {E : Type} {A B : Signature E}

@[simp] theorem Fill.src_act (F : Fill A B) (a : Cell A.rules) :
    (F.act a).src = a.src := F.assign.extends_value.source _

@[simp] theorem Fill.dst_act (F : Fill A B) (a : Cell A.rules) :
    (F.act a).dst = a.dst := F.assign.extends_value.target _

namespace Cube
variable (C : Cube Z I)
abbrev src := C.ctx.cell.src
abbrev dst := C.ctx.cell.dst

@[simp] theorem src_vertex (s : I → Bool) : (C.vertex s).src = C.src :=
  Fill.src_act _ _
@[simp] theorem dst_vertex (s : I → Bool) : (C.vertex s).dst = C.dst :=
  Fill.dst_act _ _
@[simp] theorem src_atSide (a : Action Z) (b : Bool) : (a.atSide b).src = a.src :=
  a.src_vertex _
@[simp] theorem dst_atSide (a : Action Z) (b : Bool) : (a.atSide b).dst = a.dst :=
  a.dst_vertex _

@[simp] theorem src_edge (s : I → Bool) (i : I) : (C.edge s i).src = C.src :=
  Fill.src_act _ _
@[simp] theorem dst_edge (s : I → Bool) (i : I) : (C.edge s i).dst = C.dst :=
  Fill.dst_act _ _

@[simp] theorem src_flat : C.flat.src = C.src := Fill.src_act _ _
@[simp] theorem dst_flat : C.flat.dst = C.dst := Fill.dst_act _ _
end Cube

def Parallel (x y : Cell P) := x.src = y.src ∧ x.dst = y.dst

theorem Parallel.refl (x : Cell P) : Parallel x x := ⟨rfl,rfl⟩
theorem Parallel.symm {x y : Cell P} (p : Parallel x y) : Parallel y x := ⟨p.1.symm,p.2.symm⟩
theorem Parallel.trans {x y z : Cell P} (p : Parallel x y) (q : Parallel y z) :
    Parallel x z := ⟨p.1.trans q.1,p.2.trans q.2⟩
theorem Cube.parallel (a : Action Z) (i j : Bool) : Parallel (a.atSide i) (a.atSide j) :=
  ⟨by simp,by simp⟩

theorem Run3.parallel {x y : Cell P} {l : Steps3 Z} (h : Run3 x l y) : Parallel x y := by
  induction h with
  | nil => exact .refl _
  | @cons _ _ a _ e _ ih =>
    subst_vars
    exact (Cube.parallel _ _ _).trans ih

theorem Cell3.parallel (a : Cell3 Z) : Parallel a.src a.dst := by
  obtain ⟨p,rfl⟩ := a.rep
  exact p.runs.parallel

namespace Axis
def Fits : Axis → Cell P → Cell P → Prop
  | horizontal, _, _ => True
  | vertical, x, y => x.dst = y.src

noncomputable def prod : Axis → Cell P → Cell P → Cell P
  | horizontal, x, y => x.tensor y
  | vertical, x, y => x.seq y

def path (d : Axis) (p q : Path P) (h : d.Fits (Cell.ofPath p) (Cell.ofPath q)) : Path P :=
  match d with
  | horizontal => p.tensor q
  | vertical => p.seq q h

theorem prod_mk (d : Axis) (p q : Path P) (h : d.Fits (Cell.ofPath p) (Cell.ofPath q)) :
    d.prod (Cell.ofPath p) (Cell.ofPath q) = Cell.ofPath (d.path p q h) := by
  cases d
  · rfl
  exact Cell.seq_mk p q h

theorem fits_congr {d : Axis} {x y : Cell A.rules} {a b : Cell B.rules}
    (e : x.dst = (a.dst : List E)) (g : y.src = (b.src : List E)) :
    d.Fits x y ↔ d.Fits a b := by
  cases d
  · rfl
  change x.dst = y.src ↔ a.dst = b.src
  rw [e,g]

theorem Fits.replace {d : Axis} {x y a b : Cell P} (h : d.Fits x y)
    (l : Parallel x a) (r : Parallel y b) : d.Fits a b :=
  (fits_congr (A := P.sig) (B := P.sig) (d := d) (x := x) (y := y) (a := a) (b := b) l.2 r.1).mp h

theorem act_prod {d : Axis} {x y : Cell A.rules} (F : Fill A B) (h : d.Fits x y) :
    F.act (d.prod x y) = d.prod (F.act x) (F.act y) := by
  cases d
  · exact F.assign.extends_value.tensor _ _
  · exact F.assign.extends_value.seq _ _ h

end Axis

structure Slot where
  axis : Axis
  second : Bool

def Axis.L (d : Axis) : Slot := ⟨d,false⟩
def Axis.R (d : Axis) : Slot := ⟨d,true⟩

namespace Slot
variable (w : Slot)

def Fits (x y : Cell P) := if w.second then w.axis.Fits y x else w.axis.Fits x y

noncomputable def prod (x y : Cell P) :=
  if w.second then w.axis.prod y x else w.axis.prod x y

def path (p q : Path P) (h : w.Fits (Cell.ofPath p) (Cell.ofPath q)) : Path P :=
  if e : w.second then w.axis.path q p (by simpa [Fits,e] using h)
  else w.axis.path p q (by simpa [Fits,e] using h)

def offset (q : Path P) := if w.second then q.steps.length else 0

theorem prod_mk (p q : Path P) (h : w.Fits (Cell.ofPath p) (Cell.ofPath q)) :
    w.prod (Cell.ofPath p) (Cell.ofPath q) = Cell.ofPath (w.path p q h) := by
  rcases w with ⟨d,_|_⟩
  · exact d.prod_mk p q h
  · exact d.prod_mk q p h

theorem segment (p q : Path P) (h : w.Fits (Cell.ofPath p) (Cell.ofPath q)) :
    Segment (w.offset q) p (w.path p q h) := by
  rcases w with ⟨_|_,_|_⟩
  · exact ⟨[],[],q.src,frame p.dst [] q.steps,rfl,rfl,.nil _⟩
  · exact ⟨frame [] p.src q.steps,q.dst,[],[],by simp [path,Axis.path,Path.tensor],
      List.length_map _,by simpa [path,Axis.path,Path.tensor] using q.runs.whisker [] p.src⟩
  · exact ⟨[],[],[],q.steps,by simp [path,Axis.path,Path.seq],rfl,
      by simp [path,Axis.path,Path.seq]⟩
  · have e : q.dst = p.src := h
    exact ⟨q.steps,[],[],[],by simp [path,Axis.path,Path.seq],rfl,
      by simpa [path,Axis.path,Path.seq,e] using q.runs⟩

theorem Fits.replace {w : Slot} {x y a b : Cell P} (h : w.Fits x y)
    (l : Parallel x a) (r : Parallel y b) : w.Fits a b := by
  rcases w with ⟨d,_|_⟩
  · exact Axis.Fits.replace (d := d) h l r
  · exact Axis.Fits.replace (d := d) h r l

theorem fits_iff (x y : Cell P) : w.Fits x y ↔
    (w.axis = .vertical → ((w.second = false → x.dst = y.src) ∧
      (w.second = true → y.dst = x.src))) := by
  rcases w with ⟨_|_,_|_⟩ <;> simp [Fits,Axis.Fits]

theorem act_prod {w : Slot} {x y : Cell A.rules} (F : Fill A B) (h : w.Fits x y) :
    F.act (w.prod x y) = w.prod (F.act x) (F.act y) := by
  rcases w with ⟨d,_|_⟩
  · exact Axis.act_prod (d := d) F (x := x) (y := y) h
  · exact Axis.act_prod (d := d) F (x := y) (y := x) h

end Slot
end WeakUnits.Rewriting
