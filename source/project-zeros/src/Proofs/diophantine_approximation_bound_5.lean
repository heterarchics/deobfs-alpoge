module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.diophantine_lower_bound_2
public import Proofs.betti_regulator_bound
public import Proofs.approximation_error_bounds_3
public import Proofs.bounding_exponent_existence
public import Proofs.diophantine_delta_monotone

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem local_contribution (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : weight_function_type L) (X : product_finite_type → vec_mod_q E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.alg_closure_zmod_p_unitary_approximation_setup →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 i)) →
      E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function v) q → E.closeness_condition m r (E.Z ^ k')⁻¹ (E.weighted_step_function v) → E.good_norm_condition m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
      E.eta_times_n1_minus_one * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function v) q X) (E.S.base_point (E.weighted_sum_motive σ r X)) := by
  intro k
  obtain ⟨c0, h0⟩ := main_lower_bound_estimate_diophantine_approximation_main_10 hH k
  obtain ⟨degree_formula_local_embedding_approximation, c2, h2⟩ := height_approximation_bound_diophantine_approximation_main_10 hH (k + 3)
  obtain ⟨unit_shift_lemma, matrix_divisibility_implies_subspace_preservation, h3⟩ := bounded_error_inequality hH (k + 3)
  obtain ⟨pair_four_eq_neg_2, four_element_fin_vector, h4⟩ := existence_of_bounding_exponent hH (k + 3)
  obtain ⟨pair_five_eq_inv, linear_bound_coefficient, h5⟩ := lower_bound_on_b_difference hH (k + 3)
  refine ⟨max (max degree_formula_local_embedding_approximation unit_shift_lemma) (max pair_four_eq_neg_2 pair_five_eq_inv), max (max c0 (max c2 matrix_divisibility_implies_subspace_preservation)) (max four_element_fin_vector linear_bound_coefficient), ?_⟩
  intro E hE m m' r q _ σ α τ i v X hm hmm hrm witt_map_eq hmn hi hσ sigma_fixes_beta h_sigma_exists hα0 h_alpha_le_sigma alpha_shift_formula h_good_regime chi_exists depth_bound_hypothesis hq hX
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have h_closeness_mono : ∀ {m r : ℕ} {a : bounded_measurable_function L} {δ δ' : ℝ}, δ ≤ δ' → E.closeness_condition m r δ a → E.closeness_condition m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' h1 h2 h3 h4 h5
    exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ
  have projection_preserves_inverse : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have hk : 4 * (E.g.β * (E.Z ^ (k + 3))⁻¹) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have hβ := E.g.beta_pos_x
    have e : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : (E.Z ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      nlinarith
    have h_coeff_eq_5 : 0 < E.g.β * (E.Z ^ (k + 1))⁻¹ := by positivity
    rw [e]
    calc 4 * (E.g.β * ((E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹))
        = 4 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := one_mul _
  refine h0 E (hE.mono (le_max_of_le_left (le_max_left _ _))) _ ?_ m m' r q σ α τ i v X hm hmm hrm witt_map_eq hmn
    hi hσ sigma_fixes_beta h_sigma_exists hα0 h_alpha_le_sigma alpha_shift_formula h_good_regime chi_exists depth_bound_hypothesis hq hX
  intro F hF
  have e2 := h2 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))) F
    (h_closeness_mono (projection_preserves_inverse (le_max_of_le_left (le_max_left _ _))) hF)
  have eval_rename_sum_inr_eq_aeval_map := h3 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))) F
    (h_closeness_mono (projection_preserves_inverse (le_max_of_le_left (le_max_right _ _))) hF)
  have bounded_rational_projection_from_linear_map := h4 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (h_closeness_mono (projection_preserves_inverse (le_max_of_le_right (le_max_left _ _))) hF)
  have bounded_height_and_index_main_implication := h5 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (h_closeness_mono (projection_preserves_inverse (le_max_of_le_right (le_max_right _ _))) hF)
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
