module
public import WeakUnits.Substitution
public import WeakUnits.BlockIdentity

@[expose] public section

/-! # Renaming generators and recording labels of individual occurrences -/
namespace WeakUnits.Rewriting
open Orders

variable {E : Type} {A B C : Signature E}

structure Rename (A B : Signature E) where
  box : A.Box → B.Box
  src : ∀ a, B.input (box a) = A.input a
  dst : ∀ a, B.output (box a) = A.output a

namespace Rename
variable (F : Rename A B)

def step (a : Step A.rules) : Step B.rules := ⟨a.left,F.box a.rule,a.right⟩

def word (l : History A.rules) : History B.rules := l.map F.step

def fill : Fill A B where
  insert a := Path.box _ (F.box a)
  src a := (Path.src_box _ _).trans (F.src a)
  dst a := (Path.dst_box _ _).trans (F.dst a)

@[simp] theorem expand (l : History A.rules) : F.fill.expand l = F.word l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Fill.cons,ih]
    simp [fill,Fill.one,Path.box,Path.ofStep,frame,Step.pad,word,step]

@[simp] theorem word_append (l k : History A.rules) :
    F.word (l ++ k) = F.word l ++ F.word k := List.map_append

@[simp] theorem word_frame (u v : List E) (l : History A.rules) :
    F.word (frame u v l) = frame u v (F.word l) := by
  simp only [← F.expand,Fill.framed]

theorem run {x y : Word A.rules} {l : History A.rules} (h : Run x l y) :
    Run (P := B.rules) x (F.word l) y := F.expand l ▸ F.fill.run h

def path (p : Path A.rules) : Path B.rules := ⟨p.src,p.dst,F.word p.steps,F.run p.runs⟩

@[simp] theorem fill_path (p : Path A.rules) : F.fill.path p = F.path p :=
  Path.ext rfl rfl (F.expand _)

theorem exchange {l k : History A.rules} (e : Exchange l k) : Exchange (F.word l) (F.word k) := by
  induction e with
  | refl => exact .refl _
  | trans _ _ ih jh => exact ih.trans jh
  | symm _ ih => exact ih.symm
  | swap p q u v w a b =>
    simpa only [word,List.map_append,List.map_cons,step,NW,NE,SW,SE,
      show B.rules.input = B.input from rfl,show B.rules.output = B.output from rfl,F.src,F.dst]
      using Exchange.swap (F.word p) (F.word q) u v w (F.box a) (F.box b)

def tile (a : Tile A.rules) : Tile B.rules :=
  ⟨a.left,F.box a.rule,a.lower,a.upper,a.src.trans (F.src _).symm,
    a.dst.trans (F.dst _).symm,a.balance⟩

theorem draw {x y : Line A.rules.Edge} {a : Tile A.rules} {s : Step A.rules} (h : Draw a x s y) :
    Draw (F.tile a) x (F.step s) y := by
  cases h with
  | place l r p => exact Draw.place (a := F.tile a) l r p

theorem plot {I : Type} {d : I → Tile A.rules} {x y : Line A.rules.Edge} {p : List I}
    {l : History A.rules} (h : Plot d x p l y) :
    Plot (F.tile ∘ d) x p (F.word l) y := by
  induction h with
  | nil => exact .nil _
  | cons t _ ih => exact .cons (F.draw t) ih

end Rename

variable {P : Rules} {J K : Type}

/-- The second coordinate is passive. Boundaries ignore it. -/
abbrev colored (P : Rules) (J : Type) : Signature P.Edge where
  Box := P.Box × J
  input a := P.input a.1
  output a := P.output a.1
  positive a := P.positive a.1
  coPositive a := P.coPositive a.1

namespace Color

abbrev paint (P : Rules) (j : J) : Rename P.sig (colored P J) :=
  ⟨fun b => (b,j),fun _ => rfl,fun _ => rfl⟩

abbrev erase (P : Rules) (J : Type) : Rename (colored P J) P.sig :=
  ⟨Prod.fst,fun _ => rfl,fun _ => rfl⟩

abbrev map (P : Rules) (f : J → K) : Rename (colored P J) (colored P K) :=
  ⟨fun a => (a.1,f a.2),fun _ => rfl,fun _ => rfl⟩

def tags (l : History (colored P J).rules) := l.map fun s => s.rule.2

theorem forget (l : History P) (j : J) : (erase P J).word ((paint P j).word l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem change (p : Path P) (f : J → K) (j : J) :
    (map P f).path ((paint P j).path p) = (paint P (f j)).path p := by
  refine Path.ext rfl rfl ?_
  simp [Rename.path,Rename.word,Function.comp_def,map,paint,Rename.step]

theorem forget_path (l : Path P) (j : J) : (erase P J).path ((paint P j).path l) = l :=
  Path.ext rfl rfl (forget l.steps j)

theorem tags_paint (l : History P) (j : J) :
    tags ((paint P j).word l) = l.map (fun _ => j) := by
  simp [tags,Rename.word,Function.comp_def,paint,Rename.step]

theorem tags_map (l : History (colored P J).rules) (f : J → K) :
    tags ((map P f).word l) = (tags l).map f := by
  simp [tags,Rename.word,Function.comp_def,map,Rename.step]

end Color
end WeakUnits.Rewriting
