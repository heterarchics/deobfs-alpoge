module

public import Proofs.fixed_pair_constructions
public import Proofs.weighted_sum_bound
public import Proofs.quadratic_form_energy_bound
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eisenstein_pair_membership_bound (E : main_structure_spectral_character_approximation L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) :
    E.galois_action_shift (τ, j) = (τ, j) ↔ E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ ≤ j := by
  have hm := E.m_one_ge_one
  have minpoly_nat_degree_ne_zero := E.m1_le_closure
  constructor
  · intro h
    have h2 : j + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁ * E.m₁ = j := congrArg Prod.snd h
    by_contra hc
    push_neg at hc
    have hpos : 0 < (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁ := Nat.div_pos (by omega) (by omega)
    have h3 : 0 < (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁ * E.m₁ := Nat.mul_pos hpos (by omega)
    omega
  · intro h
    have hk : (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by omega)
    show (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁) * τ, j + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁ * E.m₁) = (τ, j)
    rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem card_equals_galois_times_m1 (E : main_structure_spectral_character_approximation L) : (E.product_of_G.card : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) * E.m₁ := by
  classical
  have hm := E.m_one_ge_one
  have minpoly_nat_degree_ne_zero := E.m1_le_closure
  have ht : E.product_of_G = Finset.univ ×ˢ Finset.Ico (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) E.alg_closure_zmod_p_unitary_approximation_setup := by
    ext ⟨τ, j⟩
    simp only [main_structure_spectral_character_approximation.product_of_G, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨τ', j'⟩, hj', he⟩
      have h2 : j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁ = j := congrArg Prod.snd he
      have h1 := Nat.mod_add_div (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') E.m₁
      have h3 := Nat.mod_lt (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') (by omega : 0 < E.m₁)
      rw [mul_comm] at h1
      simp only at hj'
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨(τ, j), by simpa using h2, (eisenstein_pair_membership_bound E τ h2).2 h1⟩
  rw [ht, Finset.card_product, Finset.card_univ, Nat.card_Ico, Nat.cast_mul,
    show E.alg_closure_zmod_p_unitary_approximation_setup - (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) = E.m₁ by omega]

theorem galois_card_equals_disc_card (E : main_structure_spectral_character_approximation L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
  have h := IsGalois.card_aut_eq_finrank ℚ L
  rw [← Module.finrank_eq_card_basis E.w.b, ← h]
  try simp [Nat.card_eq_fintype_card]

theorem n1_times_card_identity (E : main_structure_spectral_character_approximation L) :
    (E.N₁ : ℝ) * (E.eta_times_n1_minus_one * (E.product_of_G.card : ℝ)) =
      ((E.N₁ : ℝ) - 1) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  have hD : (Fintype.card E.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
    exact_mod_cast (galois_card_equals_disc_card E).symm
  have h_shifted_arg_fin : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.eta_decay_rate
  rw [card_equals_galois_times_m1, hD, ← h_shifted_arg_fin, main_structure_spectral_character_approximation.eta_times_n1_minus_one]
  ring

theorem inverse_power_inequality_main_energy_and_height_bounds (E : main_structure_spectral_character_approximation L) (k : ℕ) :
    4 * (E.Z ^ (2 * k + 2))⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have norm_sum_pos : 0 < E.Z := by linarith
  rw [inv_pow, ← pow_mul, pow_add, mul_inv, mul_comm k 2]
  have h1 : 0 ≤ (E.Z ^ (2 * k))⁻¹ := by positivity
  have h2 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  nlinarith

end spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds

namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mk_X_from_element (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : product_finite_type → vec_mod_q E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁)) →
      is_admissible_packing E.w E.sc m q → E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
      dist (E.S.base_point (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X)) (E.S.base_point (E.weighted_sum_motive σ r X)) ≤
        (Real.sqrt E.N₁)⁻¹ * norm_from_origin (E.weighted_sum_motive σ r X) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, h₁⟩ := main_energy_and_height_bounds.restrict_parameters_to_smaller_exponent hH (2 * k + 2)
  obtain ⟨c₂, h₂⟩ := main_energy_and_height_bounds.weighted_sum_squared_bound (L := L) (2 * k + 2)
  obtain ⟨c₃, h₃⟩ := main_energy_and_height_bounds.quadratic_form_bound_main_energy_and_height_bounds (L := L) (2 * k + 2)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE m r q _ σ X hm hrm witt_map_eq hmn hσ h_sigma_2 hr reduce_polynomial_identity_to_S ideal_restriction_norm_bound hq hs h_approx_3 hX
  have h_approx_condition := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w_unipotent := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo := h₁ E h_approx_condition m r q σ X hm hrm witt_map_eq hmn hσ h_sigma_2 hr reduce_polynomial_identity_to_S ideal_restriction_norm_bound hq hs h_approx_3 hX
  have hrd := h₂ E h_prob_indep_bound_5 m r q σ X hm hrm witt_map_eq hmn hσ h_sigma_2 hr hq hX
  have hpi := h₃ E w_unipotent m r q σ X hσ h_sigma_2 hr hq hs hX
  have h_val_integrality := main_energy_and_height_bounds.n1_times_card_identity E
  have z_decomposition := main_energy_and_height_bounds.inverse_power_inequality_main_energy_and_height_bounds E k
  set isometry_structure := E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X with hz_property
  set exponential_nilpotent := E.weighted_sum_motive σ r X with hPc
  set e := E.g.β ^ 2 * (E.Z ^ (2 * k + 2))⁻¹ with he
  set S := ∑ j ∈ Finset.range r, σ j ^ 2 with hS
  set def_weighted_class := (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) with hDL
  set Q := E.eta_times_n1_minus_one * (E.product_of_G.card : ℝ) with hQ
  have hvol : E.S.lub_value (E.S.base_point exponential_nilpotent) = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound exponential_nilpotent exponential_nilpotent).2.1
  have le_mul_of_one : dist (E.S.base_point exponential_nilpotent) filtration_data_field_galois_approximation.o = norm_from_origin exponential_nilpotent.is_rat_of := E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm exponential_nilpotent
  have h_parallelogram : dist (E.S.base_point exponential_nilpotent) (E.S.base_point isometry_structure) ^ 2 ≤ norm_from_origin exponential_nilpotent.is_rat_of ^ 2 + norm_from_origin isometry_structure.is_rat_of ^ 2 - 2 * E.S.b isometry_structure (E.S.base_point exponential_nilpotent) := by
    have h := (E.S.pair_equiv_fin_mul.inner_product_and_distance_inequality isometry_structure exponential_nilpotent).2 (E.S.pair_equiv_fin_mul.base_point exponential_nilpotent) hvol
    first
      | (rw [E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm exponential_nilpotent] at h; exact h)
      | (erw [E.S.place.dist_projection_to_origin_eq_norm exponential_nilpotent] at h; exact h)
      | (erw [le_mul_of_one] at h; exact h)
  have h_shifted_norm_le : norm_from_origin exponential_nilpotent.is_rat_of ^ 2 ≤ norm_from_origin exponential_nilpotent ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (step_function_structure_entropy_decomposition_determinant.le_R E.S.pair_equiv_fin_mul.sub_unit_trivial exponential_nilpotent) 2
  have shift_norm_bound_2 : norm_from_origin isometry_structure.is_rat_of ^ 2 ≤ norm_from_origin isometry_structure ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (step_function_structure_entropy_decomposition_determinant.le_R E.S.pair_equiv_fin_mul.sub_unit_trivial isometry_structure) 2
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  have h_pos_n : (0 : ℝ) < E.N₁ := by linarith
  have norm_sum_pos : 0 < E.Z := by linarith [E.lower_bound_z]
  have he0 : 0 ≤ e := by
    rw [he]; exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg norm_sum_pos.le _))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (σ j)
  have modular_difference_expression_derivative : dist (E.S.base_point exponential_nilpotent) (E.S.base_point isometry_structure) ^ 2 ≤ norm_from_origin exponential_nilpotent ^ 2 - Q * S + 3 * e := by linarith
  have h1 : ((E.N₁ : ℝ) - 1) * (norm_from_origin exponential_nilpotent ^ 2 - e) ≤ ((E.N₁ : ℝ) - 1) * (def_weighted_class * S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_det_nonzero := mul_le_mul_of_nonneg_left modular_difference_expression_derivative h_pos_n.le
  have h_weighted_eq : (E.N₁ : ℝ) * (Q * S) = ((E.N₁ : ℝ) - 1) * (def_weighted_class * S) := by
    rw [← mul_assoc, h_val_integrality]; ring
  have key : (E.N₁ : ℝ) * dist (E.S.base_point exponential_nilpotent) (E.S.base_point isometry_structure) ^ 2 ≤ norm_from_origin exponential_nilpotent ^ 2 + 4 * E.N₁ * e := by
    linarith
  have graded_eigenvector_fixed : dist (E.S.base_point exponential_nilpotent) (E.S.base_point isometry_structure) ^ 2 ≤ norm_from_origin exponential_nilpotent ^ 2 / E.N₁ + 4 * e := by
    rw [← sub_nonneg]
    have hx : norm_from_origin exponential_nilpotent ^ 2 / E.N₁ + 4 * e - dist (E.S.base_point exponential_nilpotent) (E.S.base_point isometry_structure) ^ 2 =
        (norm_from_origin exponential_nilpotent ^ 2 + 4 * E.N₁ * e - E.N₁ * dist (E.S.base_point exponential_nilpotent) (E.S.base_point isometry_structure) ^ 2) / E.N₁ := by
      field_simp
    rw [hx]
    exact div_nonneg (by linarith) h_pos_n.le
  rw [dist_comm]
  have corollary_Q : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_nonneg E.g.beta_pos_x.le (inv_nonneg.2 (pow_nonneg norm_sum_pos.le _))
  have ha0 : 0 ≤ (Real.sqrt E.N₁)⁻¹ * norm_from_origin exponential_nilpotent := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (norm_nonneg_normed_cone_structure_3 _)
  refine (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg ha0 corollary_Q) two_ne_zero).1 ?_
  have main_implication_one_holds_number_theoretic_transfer : ((Real.sqrt E.N₁)⁻¹ * norm_from_origin exponential_nilpotent) ^ 2 = norm_from_origin exponential_nilpotent ^ 2 / E.N₁ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt h_pos_n.le]
    ring
  have hb2 : 4 * e ≤ (E.g.β * (E.Z ^ k)⁻¹) ^ 2 := by
    rw [he, mul_pow]
    linarith [mul_le_mul_of_nonneg_left z_decomposition (sq_nonneg E.g.β)]
  have hab := mul_nonneg ha0 corollary_Q
  rw [add_sq]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
