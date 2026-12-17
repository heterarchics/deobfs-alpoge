module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.diophantine_approximation_bound_5
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.index_restriction_decomposition
public import Proofs.quadratic_form_energy_bound
public import Proofs.measurable_partition_fiber
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace fixed_pair_constructions

open Classical in
def scaled_R_element (E : main_structure_spectral_character_approximation L) (r : ℕ) : quotient_valid_sections L := fun τ j => if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) then r else 0

open Classical in
def single_pair_indicator (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) : quotient_valid_sections L := fun τ j => if (τ, j) = W then r else 0

theorem fixed_pair_in_range (E : main_structure_spectral_character_approximation L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (h : E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ ≤ j) (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) :
    E.galois_action_shift (τ, j) = (τ, j) := by
  have hk : (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by have := E.m_one_ge_one; omega)
  show (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁) * τ, j + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁ * E.m₁) = (τ, j)
  rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem member_properties_fixed_pair_constructions (E : main_structure_spectral_character_approximation L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) :
    V.2 < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ ≤ V.2 ∧ E.galois_action_shift V = V := by
  classical
  have hm := E.m_one_ge_one
  simp only [main_structure_spectral_character_approximation.product_of_G, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hV
  obtain ⟨⟨τ', j'⟩, hj', rfl⟩ := hV
  simp only at hj'
  have h1 := Nat.mod_add_div (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') E.m₁
  have h3 := Nat.mod_lt (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') (show 0 < E.m₁ by omega)
  rw [mul_comm] at h1
  have hlt : (E.galois_action_shift (τ', j')).2 < E.alg_closure_zmod_p_unitary_approximation_setup := by
    show j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup
    omega
  have independent_on_Z : E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ ≤ (E.galois_action_shift (τ', j')).2 := by
    show E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ ≤ j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁
    omega
  exact ⟨hlt, independent_on_Z, fixed_pair_in_range E _ independent_on_Z hlt⟩

theorem sequence_E_monotone (E : main_structure_spectral_character_approximation L) {a b : ℕ} (h : a ≤ b) : E.exponential_threshold_diophantine_approximation_main_10 a ≤ E.exponential_threshold_diophantine_approximation_main_10 b := by
  unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) E.g.beta_pos_x.le
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ E.N₁ := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hN) E.g.h_eta_pos_4.le

open Classical in
theorem rename_commutes_with_extract (E : main_structure_spectral_character_approximation L) (σ : ℕ → ℝ) (r : ℕ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G)
    (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.fiber_restriction (E.multi_pair_truncation (fun _ => σ) r) V τ j k =
      if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0 := by
  obtain ⟨h1, -, h3⟩ := member_properties_fixed_pair_constructions E hV
  simp only [main_structure_spectral_character_approximation.fiber_restriction, main_structure_spectral_character_approximation.multi_pair_truncation]
  by_cases hx : (τ, j) = V
  · subst hx
    have h_coeff_eq_5 : j < E.alg_closure_zmod_p_unitary_approximation_setup := h1
    by_cases hk : k < r
    · rw [if_pos h3, if_pos ⟨h_coeff_eq_5, h3, hk⟩, if_pos ⟨rfl, hk⟩]
    · rw [if_pos h3, if_neg (fun h => hk h.2.2), if_neg (fun h => hk h.2)]
  · rw [if_neg (show ¬((τ, j) = V ∧ k < r) from fun h => hx h.1)]
    split_ifs with ha hb
    · exact (hx (hb.2.1.symm.trans ha)).elim
    · rfl
    · rfl

theorem bounded_v_le_f_upper_bound (E : main_structure_spectral_character_approximation L) {v : weight_function_type L} {f : quotient_valid_sections L} (boolean_component_weight : ∀ τ j k, v τ j k ≤ 1)
    (hf : ∀ τ j k, v τ j k ≠ 0 → k < f τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.weighted_step_function v τ k μ ≤ E.mk_word f τ k μ := by
  simp only [main_structure_spectral_character_approximation.weighted_step_function, main_structure_spectral_character_approximation.mk_word]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hk : k < f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left zero_le (boolean_component_weight τ j k)
  · have h0 : v τ j k = 0 := by
      by_contra h
      exact hk (hf τ j k h)
    rw [if_neg hk, h0, zero_mul]

theorem construction_r_bounded_by_r (E : main_structure_spectral_character_approximation L) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.fiber_sum (scaled_R_element E r) V ≤ r := by
  classical
  unfold main_structure_spectral_character_approximation.fiber_sum
  rw [Finset.sum_eq_single V]
  · simp only [scaled_R_element]
    split_ifs <;> omega
  · intro b hb le_valuation_subring
    simp only [Finset.mem_filter] at hb
    simp only [scaled_R_element]
    rw [if_neg]
    rintro ⟨_, hfix⟩
    exact le_valuation_subring (hfix.symm.trans hb.2)
  · intro hV
    simp only [scaled_R_element]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h1⟩, h2⟩)

theorem construction_W_r_bounded_by_r (E : main_structure_spectral_character_approximation L) (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.fiber_sum (single_pair_indicator W r) V ≤ r := by
  unfold main_structure_spectral_character_approximation.fiber_sum
  simp only [single_pair_indicator, Prod.mk.eta, Finset.sum_ite_eq', Finset.sum_ite_eq]
  split_ifs <;> omega

theorem condition_implication (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (h : E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q) : E.good_norm_condition m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have one_le_upsilon_2 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have upsilon_sq_pos : E.Υ ^ 2 ≤ E.Υ ^ 4 := Nat.pow_le_pow_right one_le_upsilon_2 (by norm_num)
  refine ⟨?_, ?_, h3⟩
  · have h_sq_le_fourth_2 : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := by exact_mod_cast upsilon_sq_pos
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    by_cases hY : 0 ≤ E.sc.Y ^ m
    · exact (mul_le_mul_of_nonneg_left h_sq_le_fourth_2 hY).trans h1
    · push_neg at hY
      nlinarith [mul_nonneg (neg_nonneg.mpr hY.le) (sq_nonneg (E.Υ : ℝ))]
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ (2 * r) * E.Υ ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (by omega)) upsilon_sq_pos
      _ ≤ q := h2

end fixed_pair_constructions

open fixed_pair_constructions in
theorem restrict_parameters_to_smaller_exponent (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : product_finite_type → vec_mod_q E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) →
      (∀ j, σ j - σ (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁)) →
      is_admissible_packing E.w E.sc m q → E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
      E.eta_times_n1_minus_one * (E.product_of_G.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 - E.g.β ^ 2 * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X) (E.S.base_point (E.weighted_sum_motive σ r X)) := by
  intro k
  obtain ⟨k', c₁, hC⟩ := local_contribution hH (k + 4)
  obtain ⟨c₂, hR⟩ := diophantine_approximation_existence_diophantine_approximation_main_10 hH k'
  obtain ⟨c₃, hU⟩ := sum_lower_bound_approximation_diophantine_approximation_main_10 hH (k + 2)
  obtain ⟨c₄, hN⟩ := quadratic_form_bound_main_energy_and_height_bounds (L := L) 0
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r q _ σ X hm hrm witt_map_eq hmn hanti h_sigma_2 h_sigma_exists reduce_polynomial_identity_to_S ideal_restriction_norm_bound h_sieve_bound_4
    alg_dep_matroid_closure h_upsilon_sq_bound hX => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (by omega)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (by omega)
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (by omega)
  have h_e4_ne_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (by omega)
  have hβ := E.g.beta_pos_x
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) = _
    exact Real.coe_toNNReal _ (mul_pos hβ h_z_nonneg).le
  have h_num_ne_zero : (0 : ℝ) < E.A := by rw [hA]; exact mul_pos hβ h_z_nonneg
  have h_poly_coeff_nonneg : (E.A : ℝ) ≠ 0 := h_num_ne_zero.ne'
  have sigma_nonneg : ∀ j, 0 ≤ σ j := by
    intro j
    by_cases hj : j < r
    · have := hanti hj.le
      rw [h_sigma_exists r le_rfl] at this
      exact this
    · rw [h_sigma_exists j (by omega)]
  have h_lin_indep_3 : (r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hrm) witt_map_eq
  have h_r_le_cubic : (r : ℝ) ≤ E.Z ^ 3 := h_lin_indep_3.trans (by nlinarith)
  have h_domain : E.good_norm_condition m r q := condition_implication E alg_dep_matroid_closure
  have fiber_product_bound : ∀ V ∈ E.product_of_G, E.eta_times_n1_minus_one * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) - E.g.β * (E.Z ^ (k + 4))⁻¹ ≤
      E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function (E.fiber_restriction (E.multi_pair_truncation (fun _ => σ) r) V)) q X) (E.S.base_point (E.weighted_sum_motive σ r X)) := by
    intro V hV
    obtain ⟨τ, i⟩ := V
    obtain ⟨hi, hlo, -⟩ := member_properties_fixed_pair_constructions E hV
    have hi' : i < E.alg_closure_zmod_p_unitary_approximation_setup := hi
    have h_log_ratio : E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ ≤ i := hlo
    have hv1 : ∀ τ' j k, E.fiber_restriction (E.multi_pair_truncation (fun _ => σ) r) (τ, i) τ' j k ≤ 1 := by
      intro τ' j k
      rw [rename_commutes_with_extract E σ r hV]
      split_ifs
      · rw [← Real.toNNReal_one]
        exact Real.toNNReal_le_toNNReal ((div_le_one h_num_ne_zero).mpr (h_sigma_2 k))
      · exact zero_le_one
    have h_fiber_truncation : ∀ τ' j k, E.fiber_restriction (E.multi_pair_truncation (fun _ => σ) r) (τ, i) τ' j (k + 1) ≤
        E.fiber_restriction (E.multi_pair_truncation (fun _ => σ) r) (τ, i) τ' j k := by
      intro τ' j k
      rw [rename_commutes_with_extract E σ r hV, rename_commutes_with_extract E σ r hV]
      split_ifs with h1 h2 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (hanti (Nat.le_succ k)) h_num_ne_zero.le)
      · exact (h2 ⟨h1.1, Nat.lt_of_succ_lt h1.2⟩).elim
      · exact zero_le
      · exact le_rfl
    have hvm : ∀ τ' j k, m ≤ k → E.fiber_restriction (E.multi_pair_truncation (fun _ => σ) r) (τ, i) τ' j k = 0 := by
      intro τ' j k hk
      rw [rename_commutes_with_extract E σ r hV, if_neg]
      rintro ⟨_, hk'⟩
      omega
    have h_step_fn_simple := partition_weights_and_step_functions.step_function_family_is_simple E hv1 h_fiber_truncation hvm
    have hvf : ∀ τ' j k, E.fiber_restriction (E.multi_pair_truncation (fun _ => σ) r) (τ, i) τ' j k ≠ 0 →
        k < single_pair_indicator (τ, i) r τ' j := by
      intro τ' j k h
      rw [rename_commutes_with_extract E σ r hV] at h
      split_ifs at h with hc
      · simp only [single_pair_indicator]
        rw [if_pos hc.1]
        exact hc.2
      · exact (h rfl).elim
    have val_approximation := hR E h_prob_indep_bound_5 m r _ (single_pair_indicator (τ, i) r) hm witt_map_eq hmn h_r_le_cubic
      (fun τ' j => by simp only [single_pair_indicator]; split_ifs <;> omega) h_step_fn_simple
      (fun τ' j μ => bounded_v_le_f_upper_bound E hv1 hvf τ' j μ) (fun V' => construction_W_r_bounded_by_r E (τ, i) r V')
    have hst : ∀ j, σ j - σ (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ σ j - σ (j + 1) ∧ σ j - σ (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 i) := by
      intro j
      by_cases hj : j < r
      · rcases reduce_polynomial_identity_to_S j hj with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (ideal_restriction_norm_bound j).trans (sequence_E_monotone E h_log_ratio)⟩
      · left
        rw [h_sigma_exists j (by omega), h_sigma_exists (j + 1) (by omega), sub_zero]
    have hc := hC E h_approx_condition m m r q σ σ τ i _ X hm le_rfl hrm witt_map_eq hmn hi' hanti
      (fun j => (h_sigma_2 j).trans_eq hA) h_sigma_exists h_sigma_exists (fun _ => le_rfl) hst ⟨hm, hmn, witt_map_eq, h_step_fn_simple, h_sieve_bound_4⟩ val_approximation h_domain
      h_upsilon_sq_bound hX
    have hs : ∑ j ∈ Finset.range r,
        σ j * ((E.fiber_restriction (E.multi_pair_truncation (fun _ => σ) r) (τ, i) τ i j : ℝ≥0) : ℝ) =
        (∑ j ∈ Finset.range r, σ j ^ 2) / E.A := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [rename_commutes_with_extract E σ r hV, if_pos ⟨rfl, Finset.mem_range.mp hj⟩,
        Real.coe_toNNReal _ (div_nonneg (sigma_nonneg j) h_num_ne_zero.le)]
      ring
    rw [hs] at hc
    exact hc
  have hvol : E.S.lub_value (E.S.base_point (E.weighted_sum_motive σ r X)) = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (E.weighted_sum_motive σ r X) (E.weighted_sum_motive σ r X)).2.1
  have hn_apply := hN E h_e4_ne_zero m r q σ X hanti h_sigma_2 h_sigma_exists h_sieve_bound_4 alg_dep_matroid_closure hX
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (show 0 < E.P from E.p.1.P.prop.pos)
    have h1 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
      Real.log_le_log (by positivity) E.pow_le
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos h_z_nonneg
    linarith
  have log_witness_bound : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ E.P from E.p.1.P.prop.one_lt.le))
  have upper_bound_sieve_error_offset_bounds : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.Z * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ j ∈ Finset.range r, (E.A : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (sigma_nonneg j) (h_sigma_2 j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ E.Z * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h_lin_indep_3 (by positivity)
  have hs0 : 0 ≤ ∑ j ∈ Finset.range r, σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h_red : norm_from_origin (E.weighted_sum_motive σ r X) ≤ E.A * E.Z ^ 2 := by
    rw [pow_zero, inv_one, mul_one] at hn_apply
    have hD0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
    have h1 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤
        E.Z * (E.Z * (E.A : ℝ) ^ 2) :=
      mul_le_mul hd upper_bound_sieve_error_offset_bounds hs0 h_z_nonneg.le
    have beta_le_a : E.g.β ≤ E.A := by rw [hA]; nlinarith
    have h_norm_sq : E.g.β ^ 2 ≤ (E.A : ℝ) ^ 2 := pow_le_pow_left₀ hβ.le beta_le_a 2
    have hZ2 : 2 * E.Z ^ 2 ≤ E.Z ^ 4 := by nlinarith
    have h_free_eval : (E.A : ℝ) ^ 2 * (2 * E.Z ^ 2) ≤ (E.A : ℝ) ^ 2 * E.Z ^ 4 :=
      mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
    have hA1 : (E.A : ℝ) ^ 2 ≤ (E.A : ℝ) ^ 2 * E.Z ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (E.weighted_sum_motive σ r X) := norm_nonneg_normed_cone_structure_3 _
    by_contra hcon
    push_neg at hcon
    have := mul_self_lt_mul_self (by positivity) hcon
    nlinarith
  have hdist : dist (E.S.base_point (E.weighted_sum_motive σ r X)) filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ 2 := by
    have h0 := E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm (E.weighted_sum_motive σ r X)
    calc dist (E.S.base_point (E.weighted_sum_motive σ r X)) filtration_data_field_galois_approximation.o = norm_from_origin (E.weighted_sum_motive σ r X).is_rat_of := h0
      _ ≤ norm_from_origin (E.weighted_sum_motive σ r X) := step_function_structure_entropy_decomposition_determinant.le_R E.S.pair_equiv_fin_mul.sub_unit_trivial _
      _ ≤ E.A * E.Z ^ 2 := h_red
  have h_theta_le_bound_2 : ∀ τ j k, E.multi_pair_truncation (fun _ => σ) r τ j k ≤ 1 :=
    fun τ j k => partition_weights_and_step_functions.weight_bounded_by_one_partition_fiber_structure E (σ := fun _ => σ) r (fun _ _ k => h_sigma_2 k) τ j k
  have truncation_monotone : ∀ τ j k, E.multi_pair_truncation (fun _ => σ) r τ j (k + 1) ≤ E.multi_pair_truncation (fun _ => σ) r τ j k :=
    fun τ j k => partition_weights_and_step_functions.weight_antitone_in_k E (σ := fun _ => σ) r (fun _ _ => hanti) τ j k
  have theta_eventually_lt : ∀ τ j k, m ≤ k → E.multi_pair_truncation (fun _ => σ) r τ j k = 0 :=
    fun τ j k hk => partition_weights_and_step_functions.weight_vanishes_beyond_r E _ (by omega : r ≤ k) τ j
  have h_simple := partition_weights_and_step_functions.step_function_family_is_simple E h_theta_le_bound_2 truncation_monotone theta_eventually_lt
  have truncation_degree_bound_2 : ∀ τ j k, E.multi_pair_truncation (fun _ => σ) r τ j k ≠ 0 → k < scaled_R_element E r τ j := by
    intro τ j k h
    simp only [main_structure_spectral_character_approximation.multi_pair_truncation] at h
    split_ifs at h with hc
    · simp only [scaled_R_element]
      rw [if_pos ⟨hc.1, hc.2.1⟩]
      exact hc.2.2
    · exact (h rfl).elim
  have b_in_k0 := hU E w_unipotent m r q (E.multi_pair_truncation (fun _ => σ) r) (scaled_R_element E r) X (E.S.base_point (E.weighted_sum_motive σ r X)) hm witt_map_eq hmn h_r_le_cubic
    (fun τ j => by simp only [scaled_R_element]; split_ifs <;> omega) h_simple
    (fun τ j μ => bounded_v_le_f_upper_bound E h_theta_le_bound_2 truncation_degree_bound_2 τ j μ) (fun V => construction_r_bounded_by_r E r V) h_sieve_bound_4 h_domain hX hvol hdist
  have h_energy_sum := Finset.sum_le_sum fiber_product_bound
  rw [Finset.sum_const, nsmul_eq_mul] at h_energy_sum
  have hsum : (E.product_of_G.card : ℝ) * (E.eta_times_n1_minus_one * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤
      E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X) (E.S.base_point (E.weighted_sum_motive σ r X)) := by
    linarith
  clear hC hR hU hN fiber_product_bound
  have aeval_scaling_homogeneous_norm_and_integral_dependence : E.S.b (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X) (E.S.base_point (E.weighted_sum_motive σ r X)) =
      (E.A : ℝ) * E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X) (E.S.base_point (E.weighted_sum_motive σ r X)) := by
    have h := E.S.pair_equiv_fin_mul.b_scales_linearly E.A 0 (E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X) (E.S.base_point (E.weighted_sum_motive σ r X))
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
    exact h
  have ht : (E.product_of_G.card : ℝ) ≤ E.Z ^ 2 := approximation_existence_and_bounds.card_bound_by_z_squared E
  have key : E.Z * ((E.product_of_G.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have theta_diff_eq : E.Z * ((E.product_of_G.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) =
        (E.Z ^ k)⁻¹ * (((E.product_of_G.card : ℝ) + E.Z ^ 2) / E.Z ^ 3) := by
      have h_set_eq_2 : E.Z ^ k ≠ 0 := pow_ne_zero _ h_z_nonneg.ne'
      rw [pow_add, pow_add]
      field_simp
    rw [theta_diff_eq]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    have h2 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have height_bound_witness_2 : (E.A : ℝ) * E.g.β = E.g.β ^ 2 * E.Z := by rw [hA]; ring
  have h_sum_bound_3 : (E.A : ℝ) * E.g.β * ((E.product_of_G.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤
      E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
    rw [height_bound_witness_2, mul_assoc]
    exact mul_le_mul_of_nonneg_left key (sq_nonneg _)
  have hAs : (E.A : ℝ) * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) = ∑ j ∈ Finset.range r, σ j ^ 2 := by
    field_simp
  have aeval_valuation_one_preserved : (E.A : ℝ) * ((E.product_of_G.card : ℝ) * (E.eta_times_n1_minus_one * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹) =
      E.eta_times_n1_minus_one * (E.product_of_G.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 -
        (E.A : ℝ) * E.g.β * ((E.product_of_G.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) := by
    linear_combination (E.eta_times_n1_minus_one * (E.product_of_G.card : ℝ)) * hAs
  have hfin := mul_le_mul_of_nonneg_left hsum h_num_ne_zero.le
  rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds

end
