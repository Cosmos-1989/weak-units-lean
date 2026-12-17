module
public import WeakUnits.CubeAssembly

@[expose] public section

/-! # The four edges of a square and determinacy at each corner -/
namespace WeakUnits.Rewriting
variable {P : Rules} {Z : Three P} {I : Type}

namespace Cube

noncomputable def row (S : Square Z) (j : Bool) := S.edge (duo false j) false
noncomputable def col (S : Square Z) (i : Bool) := S.edge (duo i false) true

theorem row_eq (S : Square Z) (i j : Bool) : S.edge (duo i j) false = S.row j := by
  apply edge_congr
  rintro (_|_) h
  · contradiction
  · rfl

theorem col_eq (S : Square Z) (i j : Bool) : S.edge (duo i j) true = S.col i := by
  apply edge_congr
  rintro (_|_) h
  · rfl
  · contradiction

theorem square_ext {S T : Square Z} {i j : Bool}
    (a : S.row j = T.row j) (b : S.col i = T.col i) : S = T := by
  apply corner_ext (s := duo i j) false
  rintro (_|_)
  · rw [row_eq,row_eq,a]
  · rw [col_eq,col_eq,b]

theorem corner (S : Square Z) (i j : Bool) : Compatible (S.row j) i (S.col i) j :=
  ⟨S,S.row_eq i j,S.col_eq i j⟩

noncomputable def transpose (S : Square Z) :=
  S.face (duo false false) _ (duo_inj (show true ≠ false by decide))

theorem transpose_edge (S : Square Z) (i j k : Bool) :
    S.transpose.edge (duo i j) k = S.edge (duo j i) (duo true false k) := by
  have t := duo_inj (show true ≠ false by decide)
  have e : S.transpose = S.face (duo j i) _ t := by
    apply face_congr
    rintro (_|_) h
    · exact False.elim (h true rfl)
    · exact False.elim (h false rfl)
  have g : duo i j = duo j i ∘ duo true false := by funext i; cases i <;> rfl
  rw [e,g,edge_face]

theorem row_transpose (S : Square Z) (i : Bool) : S.transpose.row i = S.col i :=
  S.transpose_edge false i false

theorem col_transpose (S : Square Z) (j : Bool) : S.transpose.col j = S.row j :=
  S.transpose_edge j false true

end Cube

/-- The two directed two-step paths around one square. -/
def Swap (a b c d : Action Z) : Prop :=
  ∃ S : Square Z, S.row false = a ∧ S.col true = b ∧ S.col false = c ∧ S.row true = d

namespace Swap
variable {a b c d a' b' c' d' : Action Z}

theorem reverse (h : Swap a b c d) : Swap c d a b := by
  obtain ⟨S,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨S.transpose,S.row_transpose _,S.col_transpose _,S.col_transpose _,S.row_transpose _⟩

theorem unique (h : Swap a b c d) (k : Swap a b c' d') : c = c' ∧ d = d' := by
  obtain ⟨S,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨T,i,j,rfl,rfl⟩ := k
  obtain rfl := Cube.square_ext i j
  exact ⟨rfl,rfl⟩

theorem start_unique (h : Swap a b c d) (k : Swap a b' c d') : b = b' ∧ d = d' := by
  obtain ⟨S,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨T,i,rfl,j,rfl⟩ := k
  obtain rfl := Cube.square_ext i j
  exact ⟨rfl,rfl⟩

theorem finish_unique (h : Swap a b c d) (k : Swap a' b c' d) : a = a' ∧ c = c' := by
  obtain ⟨S,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨T,rfl,j,rfl,i⟩ := k
  obtain rfl := Cube.square_ext i j
  exact ⟨rfl,rfl⟩

theorem start (h : Swap a b c d) : Compatible a false c false := by
  obtain ⟨S,rfl,_,rfl,_⟩ := h
  exact S.corner _ _

theorem middle (h : Swap a b c d) : Compatible a true b false := by
  obtain ⟨S,rfl,rfl,_⟩ := h
  exact S.corner _ _

theorem finish (h : Swap a b c d) : Compatible d true b true := by
  obtain ⟨S,_,rfl,_,rfl⟩ := h
  exact S.corner _ _

theorem distinct (h : Swap a b c d) : a ≠ c := by
  intro e
  subst c
  obtain ⟨D,p⟩ := Board.exists_state (a.atSide false)
  obtain ⟨_,t⟩ := Cube.support_nonempty p.symm
  exact h.start.separate p.symm t t

end Swap

theorem swappable {a b : Action Z} : (∃ c d, Swap a b c d) ↔ Compatible a true b false := by
  refine ⟨fun ⟨_,_,h⟩ => h.middle,?_⟩
  rintro ⟨S,rfl,rfl⟩
  exact ⟨_,_,S,(S.row_eq _ _).symm,(S.col_eq _ _).symm,rfl,rfl⟩

theorem Cube.rectangle (C : Cube Z I) {i j : I} (ne : i ≠ j)
    (f : Bool → Bool → I → Bool) (xi : ∀ a b, f a b i = a) (xj : ∀ a b, f a b j = b)
    (fixed : ∀ a b k, k ≠ i → k ≠ j → f a b k = f false false k) :
    Swap (C.edge (f false false) i) (C.edge (f true false) j)
      (C.edge (f false false) j) (C.edge (f false true) i) := by
  let S := C.face (f false false) _ (duo_inj ne)
  have e (a b t) : S.edge (duo a b) t = C.edge (f a b) (duo i j t) := by
    have h : S = C.face (f a b) _ (duo_inj ne) :=
      C.face_congr _ _ (fun k u => (fixed a b k (u false) (u true)).symm)
    have g : duo a b = f a b ∘ duo i j := by
      funext k; cases k
      · exact (xi _ _).symm
      · exact (xj _ _).symm
    rw [h,g,Cube.edge_face]
  exact ⟨S,e false false false,e true false true,e false false true,e false true false⟩

end WeakUnits.Rewriting
