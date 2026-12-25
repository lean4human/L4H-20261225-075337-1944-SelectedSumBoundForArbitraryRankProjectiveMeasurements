import ProjectionGram

open Matrix Finset
open scoped Matrix ComplexOrder

namespace KUM.Gram
open KUM.Marking

variable {κ H : Type*} [Fintype κ] [DecidableEq κ] [Fintype H]
variable {n : ℕ} {P : κ → Fin n → Matrix H H ℂ}
variable (F : RangeFactors P)

abbrev MarkedRank {m : ℕ} {s : Layer κ m} (i : Inside s) (a : Outcomes κ n) :=
  Fin (F.rank i.val (a i.val))

private theorem cols_ext {m : ℕ} {s : Layer κ m} {a : Outcomes κ n}
    (u v : Cols F s (restrict s a)) (h : u.1.val=v.1.val) (he : u.2.val=v.2.val) :
    u=v := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  have hh : i=j := Subtype.ext h
  subst j
  have hh' : x=y := Fin.ext he
  subst y
  rfl

def cornerInl {m : ℕ} {s : Layer κ (m+1)} (i : Inside s) (a : Outcomes κ n)
    (j : Cols F (delete s i) (restrict (delete s i) a)) :
    Cols F s (restrict s a) :=
  ⟨⟨j.1.val, mem_of_mem_erase j.1.property⟩, j.2⟩

def cornerInr {m : ℕ} {s : Layer κ (m+1)} (i : Inside s) (a : Outcomes κ n)
    (b : MarkedRank F i a) : Cols F s (restrict s a) :=
  ⟨i,b⟩

/-- Reindex a full Gram matrix as deleted columns followed by the anchor. -/
noncomputable def cornerIndex {m : ℕ} {s : Layer κ (m+1)}
    (i : Inside s) (a : Outcomes κ n) :
    Cols F (delete s i) (restrict (delete s i) a) ⊕ MarkedRank F i a ≃
      Cols F s (restrict s a) :=
  Equiv.ofBijective (Sum.elim (cornerInl F i a) (cornerInr F i a)) (by
    constructor
    · intro u v h
      cases u with
      | inl u =>
        cases v with
        | inl v =>
          exact congrArg Sum.inl (cols_ext (F:=F) u v
            (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h))
        | inr v =>
          exact ((mem_erase.mp u.1.property).1 (congrArg (fun p => p.1.val) h)).elim
      | inr u =>
        cases v with
        | inl v =>
          exact ((mem_erase.mp v.1.property).1 (congrArg (fun p => p.1.val) h).symm).elim
        | inr v =>
          exact congrArg Sum.inr (Fin.ext (congrArg (fun p => p.2.val) h))
    · rintro ⟨j,b⟩
      by_cases hj : j=i
      · subst j
        exact ⟨Sum.inr b,rfl⟩
      · have hnot : j.val ≠ i.val := fun h => hj (Subtype.ext h)
        exact ⟨Sum.inl ⟨⟨j.val, mem_erase.mpr ⟨hnot,j.property⟩⟩, b⟩,rfl⟩)

theorem cornerIndex_inr {m : ℕ} {s : Layer κ (m+1)}
    (i : Inside s) (a : Outcomes κ n) (b : MarkedRank F i a) :
    cornerIndex F i a (Sum.inr b)=⟨i,b⟩ := rfl

theorem cornerIndex_inl {m : ℕ} {s : Layer κ (m+1)}
    (i : Inside s) (a : Outcomes κ n) (b : Cols F (delete s i) (restrict (delete s i) a)) :
    cornerIndex F i a (Sum.inl b)=cornerInl F i a b := rfl

end KUM.Gram
