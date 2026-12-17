module
public import Proofs.algebraic_independence_bounding
public import Proofs.auxiliary_height_bounds
public import Proofs.height_bound_conjecture_4

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
open MvPolynomial Module diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

open Classical in
def nonzero_or_one_schanuel_main_existence (W : ι → C) (i : ι) : C := if W i = 0 then 1 else W i

theorem nonzero_or_one_ne_zero (W : ι → C) (i : ι) : nonzero_or_one_schanuel_main_existence W i ≠ 0 := by
  unfold nonzero_or_one_schanuel_main_existence
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem nonzero_or_one_mem_span (W : ι → C) (i : ι) : nonzero_or_one_schanuel_main_existence W i ∈ gen W := by
  unfold nonzero_or_one_schanuel_main_existence
  split_ifs
  · exact one_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

def cons_one_nonzero_or_one (W : ι → C) : Fin (Fintype.card ι + 1) → C :=
  Fin.cons 1 fun b => nonzero_or_one_schanuel_main_existence W ((Fintype.equivFin ι).symm b)

theorem cons_one_nonzero_or_one_mem_span (W : ι → C) (b : Fin (Fintype.card ι + 1)) : cons_one_nonzero_or_one W b ∈ gen W := by
  induction b using Fin.cases with
  | zero => simp [cons_one_nonzero_or_one]
  | succ b => simpa [cons_one_nonzero_or_one] using nonzero_or_one_mem_span W _

theorem adjoin_cons_one_eq_gen (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (cons_one_nonzero_or_one W)) = gen W := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨b, rfl⟩
    exact cons_one_nonzero_or_one_mem_span W b
  · rintro _ ⟨i, rfl⟩
    by_cases hi : W i = 0
    · rw [hi]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ ⟨(Fintype.equivFin ι i).succ, ?_⟩
      simp [cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, hi]

def pad_with_one (W : ι → C) (b : Fin (Fintype.card ι + 1)) : gen W := ⟨cons_one_nonzero_or_one W b, cons_one_nonzero_or_one_mem_span W b⟩

theorem adjoin_subtype_cons_one_eq_top (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (pad_with_one W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (pad_with_one W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (adjoin_cons_one_eq_gen W).symm ▸ z.2
  obtain ⟨z', hz', z_decomposition⟩ := hz
  exact (Subtype.ext z_decomposition : z' = z) ▸ hz'

def pair_instance_from_basis (W : ι → C) {n : ℕ} (shift_deriv : Basis (Fin n) (gen W) (Derivation ℚ (gen W) (gen W))) : Pair where
  K := gen W
  M := Fintype.card ι
  x := pad_with_one W
  x_zero := Subtype.ext (by simp [pad_with_one, cons_one_nonzero_or_one])
  x_ne b h := by
    have h' : cons_one_nonzero_or_one W b = 0 := congrArg Subtype.val h
    induction b using Fin.cases with
    | zero => simp [cons_one_nonzero_or_one] at h'
    | succ b => exact nonzero_or_one_ne_zero W _ (by simpa [cons_one_nonzero_or_one] using h')
  adjoin_eq_top_4 := adjoin_subtype_cons_one_eq_top W
  n := n
  shift_deriv := shift_deriv
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def index_map_x (T₀ : Finset ι) (s : Fin T₀.card) : Fin (Fintype.card ι + 1) :=
  (Fintype.equivFin ι (T₀.equivFin.symm s : ι)).succ

end valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
