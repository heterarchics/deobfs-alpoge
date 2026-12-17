module
public import Proofs.complexity_bound_proof
public import Proofs.weight_profile_sieve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def make_decay_params (h η : ℝ) (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (kl uniform_zero_bound : ℕ) : Parameters where
  β := h * Real.exp (-(kl * η))
  η := η
  K := kl + uniform_zero_bound
  beta_pos_x := mul_pos hh (Real.exp_pos _)
  h_eta_pos_4 := hη
  eta_bound_7 := eta_bound

def scaled_pushforward_modulus {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) :
    approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N) :=
  approximation_data_field_sieve_construction.smul ((5 * m : ℝ≥0)⁻¹)
    (push (preimage_2 (Equiv.prodComm (is_norm_on_R2 κ m → ZMod N) ↥𝓔) (matrix_word_data.equiv_is_valid _)
      (perturbed_element_construction (5 * m : ℝ≥0) Prod.fst (filter_refinement (w := w) 𝓔 N ϖ R))))

def reduce_modulus_to_qs {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs : ℕ) [NeZero qs] :
    approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod qs) :=
  injective_reindex 1 (fun _ => qs) (scaled_pushforward_modulus (w := w) 𝓔 N ϖ R)

def scale_by_five_modulus {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs q' : ℕ) [NeZero qs]
    [NeZero q'] : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod qs) :=
  approximation_data_field_sieve_construction.smul 5 (push_product_fst_snd (1 / 5) (fun _ => q') (reduce_modulus_to_qs (w := w) 𝓔 N ϖ R qs))

end spectral_character_approximation.Base
