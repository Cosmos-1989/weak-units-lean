module
public import WeakUnits.ResolutionLabels
public import WeakUnits.SiteAttachment

@[expose] public section

/-! # Adjoining one labelled representable relative to its old part -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

def cut (B : Part P) (s : P.obj y) : Part (yo y) where
  has f := B.has (P.res f s)
  stable f g h := (congrArg B.has (P.comp f g s)).mp (B.stable f h)

def adjoin (B : Part P) (s : P.obj y) : Part P where
  has t := B.has t ∨ ∃ f : C.hom _ y, P.res f s = t
  stable f _ h := h.imp (fun v => B.stable f v) (by
    rintro ⟨g,rfl⟩
    exact ⟨C.mul f g,(P.comp f g s).symm⟩)

theorem includes (B : Part P) (s : P.obj y) : Below B (adjoin B s) :=
  fun _ h => .inl h

theorem occurs (B : Part P) (s : P.obj y) : (adjoin B s).has s :=
  .inr ⟨C.unit _,P.ident _⟩

def Single (B : Part P) (s : P.obj y) :=
  ∀ {x} (f g : C.hom x y), ¬ B.has (P.res f s) → P.res f s = P.res g s → f = g

def Single.attachment {s : P.obj y} (h : Single B s) :
    Site.Attachment B (adjoin B s) (fun _ : Unit => yo y) (fun _ => cut B s) where
  atCell _ := yoneda P s
  old := includes B s
  land _ f := .inr ⟨f,rfl⟩
  boundary _ _ := Iff.rfl
  cover _ v w := ⟨(),v.resolve_left w⟩
  separate _ _ f g w _ e := Sigma.ext rfl (heq_of_eq (h f g w e))

variable {s : P.obj y} {M : SetPre C}

def Pairs (B : Part P) (s : P.obj y) (r : Label B M) (a : M.obj y) :=
  ∀ {x} (f : C.hom x y) (h : B.has (P.res f s)), r.val _ h = M.res f a

def Agrees (B : Part P) (s : P.obj y) (r : Label B M) (a : M.obj y)
    (q : Label (adjoin B s) M) :=
  q.restr (includes B s) = r ∧ q.val s (occurs B s) = a

theorem Single.join (h : Single B s) {r : Label B M} {a : M.obj y} (e : Pairs B s r a) :
    ∃ q, Agrees B s r a q := by
  obtain ⟨q,⟨l,j⟩,_⟩ := h.attachment.pushout r (fun _ => (yoneda M a).label)
    (fun _ f v => e f v)
  exact ⟨q,l,(q.congr (occurs B s) _ (P.ident s).symm).trans
    ((j () (C.unit _)).trans (M.ident a))⟩

theorem join_ext {r t : Label (adjoin B s) M}
    (l : r.restr (includes B s) = t.restr (includes B s))
    (a : r.val s (occurs B s) = t.val s (occurs B s)) : r = t := by
  apply Label.ext
  rintro x w (v|⟨f,rfl⟩)
  · exact Label.at_eq l w v
  exact (r.natural f s (occurs B s)).trans
    ((congrArg (M.res f) a).trans (t.natural f s (occurs B s)).symm)

end WeakUnits.Theta.Attachment
