module
public import WeakUnits.Rewriting

@[expose] public section

/-!
# The free word calculus for two-cells

Vertical multiplication is concatenation. Tensor product performs the
left history and then the right history. The rectangular interchange law
is a consequence of the elementary exchanges on words.
-/
namespace WeakUnits.Rewriting
variable {P : Rules} {x y z u v w : Word P} {l k m : History P}

/-- One step on the left commutes past a step on the right. -/
theorem interchange_step (a b : Step P) :
    Exchange [Step.pad [] b.src a,Step.pad a.dst [] b]
      [Step.pad a.src [] b,Step.pad [] b.dst a] := by
  simpa [Step.pad,Step.src,Step.dst,NW,NE,SW,SE] using
    Exchange.swap [] [] a.left (a.right ++ b.left) b.right a.rule b.rule

theorem interchange_left (a : Step P) (h : Run u k v) :
    Exchange (Step.pad [] u a :: frame a.dst [] k)
      (frame a.src [] k ++ [Step.pad [] v a]) := by
  induction h with
  | nil => exact .refl _
  | @cons u v b k e _ ih =>
    subst u
    exact ((interchange_step a b).suffix (frame a.dst [] k)).trans
      (ih.prepend [Step.pad a.src [] b])

theorem interchange (f : Run x l y) (g : Run u k v) :
    Exchange (frame [] u l ++ frame y [] k)
      (frame x [] k ++ frame [] v l) := by
  induction f with
  | nil => simp [frame,Exchange.refl]
  | @cons x y a l e _ ih =>
    subst x
    have p := (interchange_left a g).suffix (frame [] v l)
    rw [List.append_assoc] at p
    exact (ih.prepend [Step.pad [] u a]).trans p

structure Path (P : Rules) where
  src : Word P
  dst : Word P
  steps : History P
  runs : Run src steps dst

namespace Path
def agree (p q : Path P) : Prop := p.src = q.src ∧ Exchange p.steps q.steps

theorem end_eq {p q : Path P} (h : agree p q) : p.dst = q.dst := by
  have t := h.2.preserves.mp p.runs
  rw [h.1] at t
  exact t.dst_eq q.runs

def setoid (P : Rules) : Setoid (Path P) where
  r := agree
  iseqv := ⟨fun _ => ⟨rfl,.refl _⟩,fun h => ⟨h.1.symm,h.2.symm⟩,
    fun h e => ⟨h.1.trans e.1,h.2.trans e.2⟩⟩

def id (x : Word P) : Path P := ⟨x,x,[],.nil x⟩
def ofStep (a : Step P) : Path P := ⟨a.src,a.dst,[a],Run.single _⟩
def box (P : Rules) (b : P.Box) := ofStep (P := P) ⟨[],b,[]⟩

def seq (p q : Path P) (e : p.dst = q.src) : Path P :=
  ⟨p.src,q.dst,p.steps ++ q.steps,p.runs.append (e.symm ▸ q.runs)⟩

def whisker (x y : Word P) (p : Path P) : Path P :=
  ⟨x ++ p.src ++ y,x ++ p.dst ++ y,frame x y p.steps,p.runs.whisker x y⟩

def tensor (p q : Path P) : Path P where
  src := p.src ++ q.src
  dst := p.dst ++ q.dst
  steps := frame [] q.src p.steps ++ frame p.dst [] q.steps
  runs := (p.runs.whisker [] q.src).append (by simpa using q.runs.whisker p.dst [])

theorem agree_seq {p q p' q' : Path P} (h : agree p p') (k : agree q q')
    (e : p.dst = q.src) (e' : p'.dst = q'.src) : agree (p.seq q e) (p'.seq q' e') :=
  ⟨h.1,h.2.append k.2⟩

theorem append_eq {α : Type} {a b c d : List α} (e : a = b) (f : c = d) :
    a ++ c = b ++ d := by rw [e,f]

theorem agree_tensor {p q p' q' : Path P} (h : agree p p') (k : agree q q') :
    agree (p.tensor q) (p'.tensor q') := by
  refine ⟨append_eq h.1 k.1,?_⟩
  simp only [tensor,k.1,end_eq h]
  exact (h.2.whisker _ _).append (k.2.whisker _ _)

theorem interchange (p p' q q' : Path P) (ep : p.dst = p'.src) (eq : q.dst = q'.src) :
    agree ((p.seq p' ep).tensor (q.seq q' eq))
      ((p.tensor q).seq (p'.tensor q') (append_eq ep eq)) := by
  refine ⟨rfl,?_⟩
  simp only [seq,tensor,frame_append,ep,← eq,List.append_assoc]
  have t := (Rewriting.interchange p'.runs q.runs).suffix (frame p'.dst [] q'.steps)
  simp only [List.append_assoc] at t
  exact t.prepend _

end Path

def Cell (P : Rules) := Quotient (Path.setoid P)
namespace Cell

def ofPath (p : Path P) : Cell P := Quotient.mk _ p
theorem eq {p q : Path P} : ofPath p = ofPath q ↔ Path.agree p q :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := Path.setoid P) h⟩

def src : Cell P → Word P := Quotient.lift Path.src (fun _ _ h => h.1)
def dst : Cell P → Word P := Quotient.lift Path.dst (fun _ _ h => Path.end_eq h)
def count : Cell P → Nat := Quotient.lift (fun p => p.steps.length) (fun _ _ h => h.2.length)
def id (x : Word P) := ofPath (Path.id x)
def box (P : Rules) (b : P.Box) := ofPath (Path.box P b)

def tensor : Cell P → Cell P → Cell P :=
  Quotient.lift₂ (fun p q => ofPath (p.tensor q)) (fun _ _ _ _ h k =>
    eq.mpr (Path.agree_tensor h k))

/-- Totalization used to state the equations. The matching condition
is retained in all laws of vertical composition. -/
noncomputable def seq : Cell P → Cell P → Cell P := by
  classical
  refine Quotient.lift₂
    (fun p q : Path P => if e : p.dst = q.src then ofPath (p.seq q e) else ofPath p) ?_
  intro p q p' q' h k
  have e : p.dst = p'.dst := Path.end_eq h
  have f : q.src = q'.src := k.1
  split <;> split
  · exact eq.mpr (Path.agree_seq h k _ _)
  · exact False.elim (by apply ‹p'.dst ≠ q'.src›; rw [← e,← f]; assumption)
  · exact False.elim (by apply ‹p.dst ≠ q.src›; rw [e,f]; assumption)
  · exact eq.mpr h

theorem seq_mk (p q : Path P) (e : p.dst = q.src) :
    seq (ofPath p) (ofPath q) = ofPath (p.seq q e) := by
  classical
  unfold seq ofPath
  exact dite_eq_left e

@[simp] theorem tensor_mk (p q : Path P) :
    tensor (ofPath p) (ofPath q) = ofPath (p.tensor q) := rfl

theorem rep (a : Cell P) : ∃ p, a = ofPath p := Quotient.inductionOn a fun p => ⟨p,rfl⟩

@[simp] theorem src_mk (p : Path P) : src (ofPath p) = p.src := rfl
@[simp] theorem dst_mk (p : Path P) : dst (ofPath p) = p.dst := rfl
@[simp] theorem count_mk (p : Path P) : count (ofPath p) = p.steps.length := rfl

end Cell
end WeakUnits.Rewriting
