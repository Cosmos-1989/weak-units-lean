module
public import WeakUnits.DisjointTowers
public import WeakUnits.TowerCoordinates

@[expose] public section

/-! # The universal property on each layer and strict arrow decomposition -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}
variable {D : Type} {R : Signature D d w} {g : FaceMap T R} {L : Layer R}
    {s : Separated f}

variable (s) (p : ∀ i, Step ((f i).seq g) (A i) L)

def mergeVal {b : B} : At f A b → L.X (g.map b)
  | .put i a x => (p i).val a x

def merge : Step g (layer s A) L where
  val _ := mergeVal p
  mult := by
    intro k a b c h x y
    change At f A a at x
    change At f A b at y
    cases x with | put i a x =>
      cases y with | put j b y =>
        have e : i = j := s.same h
        subst j
        obtain ⟨u,q⟩ := s.lift h
        have et := T.unique h ((f i).joint q)
        subst c
        change mergeVal p (multiply s A h (.put i a x) (.put i b y)) =
          L.op (g.joint h) ((p i).val a x) ((p i).val b y)
        erw [multiply_put (A := A) s q]
        exact (p i).mult q x y

theorem project (i : I) : (put s A i).seq (merge s p) = p i := rfl

theorem unique {s : Separated f} {r t : Step g (layer s A) L}
    (e : ∀ i, (put s A i).seq r = (put s A i).seq t) : r = t := by
  apply Step.ext
  intro b x
  change At f A b at x
  cases x with
  | put i a x => exact congrArg (fun z => z.val a x) (e i)

section
variable {G H : Type} {P : Signature G d w} {Q : Signature H d w}
    {a : FaceMap P Q} {M : Layer P} {N : Layer Q} {U : Tower w M.next n}
    {V : Tower w N.next n} {h : d < w}

def rest (u : Strict a (.step h M U) (.step h N V)) :
    Strict (Tower.Coord.head u).next U V := by
  cases u with | step _ v => exact v

theorem asStep (u : Strict a (.step h M U) (.step h N V)) :
    Strict.step (Tower.Coord.head u) (rest u) = u := by cases u; rfl

theorem asLast (u : Strict a (.last M) (.last N)) :
    Strict.last (Tower.Coord.head u) = u := by cases u; rfl

end

end
end WeakUnits.Cells.Native.Union
