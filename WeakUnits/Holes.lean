module
public import WeakUnits.Tracking

@[expose] public section

/-! # Linear contexts and substitution with named holes -/
namespace WeakUnits.Rewriting
open Color

variable {P : Rules} {A B : Signature P.Edge} {E : Type}

abbrev Signature.sum (A B : Signature E) : Signature E where
  Box := A.Box ⊕ B.Box
  input := Sum.elim A.input B.input
  output := Sum.elim A.output B.output
  positive := by rintro (a|b); exact A.positive _; exact B.positive _
  coPositive := by rintro (a|b); exact A.coPositive _; exact B.coPositive _

abbrev slots (P : Rules) (A : Signature P.Edge) := A.sum P.sig

def Fill.join {A B C : Signature E} (f : Fill A C) (g : Fill B C) : Fill (A.sum B) C where
  insert := Sum.elim f.insert g.insert
  src := by rintro (a|b); exact f.src a; exact g.src b
  dst := by rintro (a|b); exact f.dst a; exact g.dst b

def Fill.plug (F : Fill A P.sig) := F.join (Fill.unit P.sig)

def Fill.painted (F : Fill A P.sig) : Fill A (colored P (Option A.Box)) where
  insert i := (paint P (some i)).path (F.insert i)
  src := F.src
  dst := F.dst

def Fill.mark (F : Fill A P.sig) : Fill (slots P A) (colored P (Option A.Box)) :=
  F.painted.join (paint P none).fill

theorem Fill.forget_mark (F : Fill A P.sig) : F.mark.comp (erase P _).fill = F.plug := by
  apply Fill.ext
  rintro (i|b)
  · exact (Rename.fill_path _ _).trans (forget_path _ _)
  · exact (erase P (Option A.Box)).fill.path_box _

def Fill.Complete (F : Fill A P.sig) : Prop := ∀ i, Full (A.input i) (F.insert i).steps

def slot {J K : Type} : J ⊕ K → Option J := Sum.elim some (fun _ => none)

def holes (l : History (slots P A).rules) : List A.Box := l.filterMap (fun s => slot s.rule)

def Linear (l : History (slots P A).rules) : Prop :=
  (holes l).Nodup ∧ ∀ i, i ∈ holes l

variable {l k : History (slots P A).rules}

@[simp] theorem holes_append (l k : History (slots P A).rules) :
    holes (l ++ k) = holes l ++ holes k := List.filterMap_append

@[simp] theorem holes_frame (u v : Word P) (l : History (slots P A).rules) :
    holes (frame u v l) = holes l := by
  simp [frame,holes,Function.comp_def,Step.pad]

theorem holes_mem {i : A.Box} : i ∈ holes l ↔ ∃ s ∈ l, s.rule = Sum.inl i := by
  have test (a : A.Box ⊕ P.Box) : slot a = some i ↔ a = Sum.inl i := by
    cases a <;> simp [slot]
  rw [holes,List.mem_filterMap]
  exact exists_congr fun a => and_congr_right (fun _ => test a.rule)

theorem Exchange.boxes {P : Rules} {l k : History P} (e : Exchange l k) :
    (l.map Step.rule).Perm (k.map Step.rule) := by
  induction e with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | swap p q u v w a b =>
    rw [List.map_append,List.map_append]
    exact (List.Perm.swap b a (q.map Step.rule)).append_left _

theorem Exchange.holes_perm (e : Exchange l k) : (holes l).Perm (holes k) := by
  have h (l : History (slots P A).rules) :
      holes l = (l.map Step.rule).filterMap (slot (J := A.Box) (K := P.Box)) :=
    List.filterMap_map.symm
  rw [h,h]
  exact e.boxes.filterMap _

theorem Linear.transport (h : Linear l) (e : Exchange l k) : Linear k :=
  ⟨e.holes_perm.nodup h.1,fun i => e.holes_perm.mem_iff.mp (h.2 i)⟩

/-- An ordinary two-arrow in which each distinguished symbol occurs
exactly once. Unselected letters may repeat arbitrarily. -/
structure Context (P : Rules) (A : Signature P.Edge) where
  cell : Cell (slots P A).rules
  valid : ∃ p, cell = Cell.ofPath p ∧ Linear p.steps

namespace Context

def ofPath (p : Path (slots P A).rules) (h : Linear p.steps) : Context P A :=
  ⟨Cell.ofPath p,p,rfl,h⟩

theorem ext {s t : Context P A} (e : s.cell = t.cell) : s = t := by
  cases s; cases t; cases e; rfl

theorem rep (s : Context P A) : ∃ p h, s = ofPath p h := by
  obtain ⟨p,e,h⟩ := s.valid
  exact ⟨p,h,ext e⟩

theorem linear {s : Context P A} {p : Path (slots P A).rules}
    (e : s.cell = Cell.ofPath p) : Linear p.steps := by
  obtain ⟨q,t,h⟩ := s.valid
  exact h.transport (Cell.eq.mp (t.symm.trans e)).2

noncomputable def fill (s : Context P A) (F : Fill A P.sig) : Cell P := F.plug.act s.cell
noncomputable def coloredCell (s : Context P A) (F : Fill A P.sig) :
    Cell (colored P (Option A.Box)).rules := F.mark.act s.cell

theorem erase_eq (s : Context P A) (F : Fill A P.sig) :
    (erase P _).fill.act (s.coloredCell F) = s.fill F := by
  rw [coloredCell,← Fill.act_comp,Fill.forget_mark]
  rfl

def Placed (s : Context P A) (F : Fill A P.sig) (D : Board P) (c : D.Event → Option A.Box) :=
  D.Marks (s.coloredCell F) c

variable {s t : Context P A} {D : Board P} {F : Fill A P.sig} {c b : D.Event → Option A.Box}

theorem Placed.state (h : s.Placed F D c) : s.fill F = D.state :=
  (s.erase_eq F).symm.trans (Board.Marks.erase_eq h)

theorem Placed.unique (h : s.Placed F D c) (g : s.Placed F D b) : c = b :=
  Board.Marks.unique h g

theorem placed_of_fill (h : s.fill F = D.state) : ∃ c, s.Placed F D c :=
  Board.marks_of_erase ((s.erase_eq F).trans h)

end Context
end WeakUnits.Rewriting
