module

public import Proofs.det_congruence_specialization
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller

namespace witt_vector_coeff

variable {p : ℕ} [Fact p.Prime]

theorem coeff_as_sum_indicator {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (l : ℕ) :
    witt_vector_finsupp_sum r l = ∑ k, if decode_node A k = l then r k else 0 := by
  unfold witt_vector_finsupp_sum
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem finsum_zero_eq_zero {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) : witt_vector_finsupp_sum r 0 = 0 := by
  rw [coeff_as_sum_indicator]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : decode_node A k ≠ 0 := by simp [decode_node]
  simp [this]

theorem finfun_eval_at_index {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (k : A) : witt_vector_finsupp_sum r (decode_node A k) = r k := by
  rw [coeff_as_sum_indicator, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(decode_node A).injective.ne hb]
  · simp

theorem coeff_congruence_mod_pow {A : Type} [Fintype A] (n : ℕ) (r r' : A → witt_vector_over_Zp p)
    (h : ∀ k, (p : witt_vector_over_Zp p) ^ n ∣ r k - r' k) : (witt_vector_finsupp_sum r).SubmoduleRelation n (witt_vector_finsupp_sum r') := by
  intro l
  rw [coeff_as_sum_indicator, coeff_as_sum_indicator, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem matrix_row_finsum_property {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_linear_independent w) (α : σ) :
    (witt_vector_finsupp_sum (w α)).witt_vector_is_unit_coeff := by
  have kernel_nonzero_2 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp kernel_nonzero_2
  exact ⟨decode_node A l, by rw [finfun_eval_at_index]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end witt_vector_coeff

open witt_vector_coeff in
theorem main_result_4 : witt_vector_coeff := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have has_deriv_at_smul_single : ∀ α (j : Fin (m + 1)), R.Λ.line (witt_vector_finsupp_sum (w α)) ((j : ℕ) + 1) =
      R.Λ.line (witt_vector_finsupp_sum (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (finsum_zero_eq_zero _) (finsum_zero_eq_zero _) (matrix_row_finsum_property hw α) (by omega)
      (coeff_congruence_mod_pow _ _ _ (hc α))
  unfold build_multilinear_map_from_structure
  simp only [has_deriv_at_smul_single]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
