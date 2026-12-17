module

public import Proofs.lattice_encoding_bounds
public import Proofs.sieve_weighted_indicator
public import Proofs.step_matrix_transform

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.sieve_construction_estimates

open Classical in
def filtered_index_finset (η : ℝ) (i₀ uniform_zero_bound : ℕ) : Finset ℕ :=
  (Finset.range (i₀ + uniform_zero_bound)).filter fun i => exp_in_range_condition η ((i : ℤ) - i₀)

theorem base_case_coefficient_identity {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) {m : ℕ} (hm : 1 ≤ m) (i₀ uniform_zero_bound : ℕ)
    (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / η⌉₊) (i : ℕ) :
    (masked_matrix_lattice_encoding_matrix_bounds η m i).iterative_join h η = normalization_structure.weighted_indicator_sum_sieve_approximation_3 (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound) (filtered_index_finset η i₀ uniform_zero_bound) m i := by
  rw [weighted_matrix_transform_identity hh hη eta_bound i₀ uniform_zero_bound]
  congr 1
  funext j k
  by_cases hb : exp_in_range_condition η k
  · have transition_matrix_existence : 0 ≤ k := by
      by_contra hneg
      have hk : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hneg))
      have h_eta_identity : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.mpr h_eta_identity
      linarith [hb.1]
    have from_membership : k < uniform_zero_bound := by
      have hl := Real.log_le_log (Real.exp_pos _) hb.2
      rw [Real.log_exp] at hl
      have h2 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have h3 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]; linarith
      have h4 : Real.log 2 / η ≤ (uniform_zero_bound : ℝ) := by
        rw [h_coeff_integrality]; exact Nat.le_ceil _
      have h5 : ((k + 1 : ℤ) : ℝ) < ((uniform_zero_bound : ℤ) : ℝ) := by push_cast; linarith
      have reduction_coordinate_height_dichotomy : k + 1 < (uniform_zero_bound : ℤ) := by exact_mod_cast h5
      omega
    have hU : (k + (i₀ : ℤ)).toNat ∈ filtered_index_finset η i₀ uniform_zero_bound := by
      simp only [filtered_index_finset, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
      rw [e]; exact hb
    unfold masked_matrix_lattice_encoding_matrix_bounds weighted_membership_matrix
    rw [if_pos hb, if_pos ⟨by omega, by omega, hU⟩]
    exact (weight_ratio_identity hm i j k).symm
  · unfold masked_matrix_lattice_encoding_matrix_bounds weighted_membership_matrix
    rw [if_neg hb, if_neg]
    rintro ⟨h0, -, hU⟩
    simp only [filtered_index_finset, Finset.mem_filter, Finset.mem_range] at hU
    apply hb
    have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
    have h3 := hU.2
    rw [e] at h3
    exact h3

end spectral_character_approximation.Base.weighted_indicator_approximation
