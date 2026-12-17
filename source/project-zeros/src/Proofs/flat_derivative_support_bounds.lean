module

public import Proofs.sieve_weighted_bounds
public import Proofs.large_param_existence_2
public import Proofs.bilinear_estimate_bound_2
public import Proofs.diophantine_approx_bound_3
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.eigenvalue_count_regulator_bounds
public import Proofs.measurable_partition_fiber
public import Proofs.cardinality_subset_bound
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.bilinear_form_lower_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace flat_derivative_support_bounds

theorem scaled_bound_preserved (E : main_structure_spectral_character_approximation L) {v : main_structure_spectral_character_approximation.weight_function_type L} {s : ℝ} (hs : 0 < s)
    (boolean_component_weight : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.weighted_step_function v τ k μ : ℝ) ≤ s := by
  set v' : main_structure_spectral_character_approximation.weight_function_type L := fun τ j d => E.A * v τ j d / s.toNNReal with hv'
  have hs' : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs
  have h1 : ∀ τ j d, v' τ j d ≤ 1 := by
    intro τ j d
    rw [hv', div_le_one hs', ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hs.le]
    exact boolean_component_weight τ j d
  have h2 : (E.weighted_step_function v' τ k μ : ℝ) ≤ 1 := by
    exact_mod_cast main_structure_spectral_character_approximation.main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_bounded_by_one_partition_fiber_structure E h1 τ k μ
  have h3 : (E.weighted_step_function v' τ k μ : ℝ) = (E.A : ℝ) / s * (E.weighted_step_function v τ k μ : ℝ) := by
    simp only [main_structure_spectral_character_approximation.weighted_step_function, hv']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.coe_toNNReal _ hs.le]
    ring
  rw [h3] at h2
  calc (E.A : ℝ) * (E.weighted_step_function v τ k μ : ℝ) = s * ((E.A : ℝ) / s * (E.weighted_step_function v τ k μ : ℝ)) := by
        field_simp
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs.le
    _ = s := mul_one s

theorem flat_bounded_by_n (E : main_structure_spectral_character_approximation L) {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {M : ℕ} (h0 : ∀ τ u, 0 ≤ f τ u)
    (hM : ∀ τ u, f τ u ≤ M) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ f τ j ≤ M := by
  unfold main_structure_spectral_character_approximation.flat
  apply Nat.floor_le_of_le
  by_cases kernel_nonzero_2 : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j).Nonempty
  · obtain ⟨y, hy⟩ := kernel_nonzero_2
    have hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨μ, _, rfl⟩
      exact h0 _ _
    refine (csInf_le hb hy).trans ?_
    obtain ⟨μ, _, rfl⟩ := hy
    exact hM _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp kernel_nonzero_2, Real.sInf_empty]
    positivity

theorem flat_support_separated (E : main_structure_spectral_character_approximation L) {a₀ : ℝ} {f g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hg0 : ∀ τ u, 0 ≤ g τ u)
    (hd : ∀ τ u, f τ u = 0 ∨ g τ u = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hf : E.flat a₀ f τ j ≠ 0) :
    E.flat a₀ g τ j = 0 := by
  unfold main_structure_spectral_character_approximation.flat at hf ⊢
  have h1 : 1 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j) :=
    Nat.floor_pos.mp (Nat.pos_of_ne_zero hf)
  have kernel_nonzero_2 : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at h1
    norm_num at h1
  obtain ⟨_, μ₀, hμ₀, rfl⟩ := kernel_nonzero_2
  have rational_in_zmultiples_implies_zero : f τ (Real.log (a₀ / μ₀)) ≠ 0 := by
    intro h0
    have hle : sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j) ≤ f τ (Real.log (a₀ / μ₀)) := by
      by_cases hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j)
      · exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
      · rw [Real.sInf_of_not_bddBelow hb, h0]
    rw [h0] at hle
    linarith
  have hg : g τ (Real.log (a₀ / μ₀)) = 0 := (hd τ _).resolve_left rational_in_zmultiples_implies_zero
  have hb : BddBelow ((fun μ => g τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    exact hg0 _ _
  have hle : sInf ((fun μ => g τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j) ≤ 0 := by
    rw [← hg]
    exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
  exact Nat.floor_of_nonpos hle

theorem implies_flat_derivative_support_bounds (E : main_structure_spectral_character_approximation L) {m q : ℕ} (h : E.size_condition_diophantine_approximation_main_10_3 m m q) : E.good_norm_condition m (m / 2) q := by
  apply main_structure_spectral_character_approximation.double_F_counting_implies_F_counting (E := E)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans ?_ h2, h3⟩
  have hP : 1 ≤ E.P := le_trans (by norm_num) E.lower_bound_on_M
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hP (Nat.mul_div_le m 2))


theorem support_element_bounds {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
    (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (hx : 3 ≤ tendsto_to_zero_transverse_tendsto.x) (p : R.supp) (hp : p ∈ R.min_as_double_indicator_sum) :
    1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling ∧ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ R.Z ∧ (tendsto_to_zero_transverse_tendsto.I : ℝ) ≤ R.Z ∧ ((p.1.1.P : ℕ) : ℝ) ≤ R.Z ∧ 0 < tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 ∧
      tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 ∧
      (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) := by
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ R.Z := R.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < R.Z := by linarith
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hq : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.two_le
  have zero_character_bounded_denominator : (0 : ℝ) < R.q₀ := by linarith
  have ha : 0 ≤ a := R.a_nonneg
  have h_quadratic_eq : (R.q₀ : ℝ) ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ (8 : ℕ) ≤ R.Z := by
    refine le_trans ?_ R.z_upper_bound
    refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_x_le_pow8 : tendsto_to_zero_transverse_tendsto.x ^ (8 : ℕ) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))) h_quadratic_eq
  have nonvanishing_log_representation : 0 < Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_pos (by linarith)
  have h_log_finrank_le : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := Real.log_le_self hx0.le
  have hm1 : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := Nat.ceil_pos.mpr (by positivity)
  have h_map_poly_lower_bnd : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by exact_mod_cast hm1
  have iterate_grow_bound : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (8 : ℕ) := by
    have h1 : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) < tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := pow_le_pow_left₀ nonvanishing_log_representation.le h_log_finrank_le 2
    have h3 : tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 2 := mul_le_mul_of_nonneg_left h2 hx0.le
    have h5 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := one_le_pow₀ hx1
    have reduction_coordinate_height_dichotomy : (2 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 5 := le_trans (by linarith) (le_self_pow₀ hx1 (by norm_num))
    have z_sub_x_ne_zero : tendsto_to_zero_transverse_tendsto.x ^ 3 * 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ 5 := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by positivity)
    have h7 : tendsto_to_zero_transverse_tendsto.x ^ 8 = tendsto_to_zero_transverse_tendsto.x ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ 5 := by ring
    have h_sub_ne_zero : tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 2 = tendsto_to_zero_transverse_tendsto.x ^ 3 := by ring
    rw [h7]
    linarith
  have hPc : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.mp hp).2
  have h_pow_bound_8 : (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    rcases (R.mem_supp p.1).mp p.2 with h | h
    · exact h.2
    · exfalso
      have := R.q_le_k0
      omega
  have lam_pow_bound : (5 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (R.pl p.1 p.2).lower_bound_on_M
  have hP0 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by linarith
  have h_theta : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h_pow_bound_8
    exact this.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (by positivity) R.sieve_height_bound
  have ha0 : 0 < tendsto_to_zero_transverse_tendsto.a₀ := mul_pos hh hx0
  have hβ : (R.L' p).g.β = tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 := (R.beta_preserved p.1 p.2).trans R.β_eq
  have h_frac_simplify : tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 = tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have h_scaled_var_pos : 0 < tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by rw [h_frac_simplify]; exact div_pos (mul_pos (by linarith) ha0) hP0
  have hqm : (R.q₀ : ℝ) ^ 3 * tendsto_to_zero_transverse_tendsto.log_sq_ceiling ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left iterate_grow_bound (by positivity)) h_quadratic_eq
  refine ⟨hm1, ?_, ?_, ?_, h_scaled_var_pos, ?_, ?_, ?_⟩
  · linarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (8 : ℕ)) hq3]
  · refine le_trans tendsto_to_zero_transverse_tendsto.principal_ideal_in_integral_closure (le_trans ?_ R.z_upper_bound)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : a ≤ 4 * (a + 30))) ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3) (one_le_pow₀ hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (8 : ℕ))]
  · have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z :=
      Real.coe_toNNReal _ (by rw [hβ]; exact mul_nonneg (div_nonneg ha0.le (by positivity)) h_z_nonneg.le)
    rw [hA, hβ, h_frac_simplify, div_mul_eq_mul_div, div_le_div_iff₀ hP0 (by positivity)]
    have h1 : tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ * (R.q₀ : ℝ) ^ 3 ≤ tendsto_to_zero_transverse_tendsto.a₀ * R.Z := by nlinarith
    have h2 : tendsto_to_zero_transverse_tendsto.a₀ * R.Z ≤ tendsto_to_zero_transverse_tendsto.a₀ * R.Z * ((p.1.1.P : ℕ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · rw [hβ, h_frac_simplify, div_le_div_iff₀ (by positivity) hP0]
    have h1 : tendsto_to_zero_transverse_tendsto.a₀ * ((p.1.1.P : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.a₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h_theta ha0.le
    have h3 : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ * (R.q₀ : ℝ) ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right h_map_poly_lower_bnd h3]
  · have hr : tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ (8 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx0.le]
      congr 1
      exact_mod_cast Real.rpow_natCast tendsto_to_zero_transverse_tendsto.x 8
    rw [hr, hβ, h_frac_simplify, pow_one]
    show tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z⁻¹ ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ / ((p.1.1.P : ℕ) : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ (8 : ℕ))⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((p.1.1.P : ℕ) : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (8 : ℕ) ≤ (R.q₀ : ℝ) ^ 3 * R.Z :=
      mul_le_mul h_theta h_x_le_pow8 (by positivity) (by positivity)
    have h2 : tendsto_to_zero_transverse_tendsto.a₀ * (((p.1.1.P : ℕ) : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (8 : ℕ)) ≤ tendsto_to_zero_transverse_tendsto.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) :=
      mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) := by positivity
    nlinarith

end flat_derivative_support_bounds

theorem main_bilinear_form_estimate (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L, (∀ p b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v p b)) →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      ∀ p ∈ R.min_as_double_indicator_sum,
        (R.dense_embedding p.1).b (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) ≤
            ∑ b, ((R.L' p).A : ℝ) * automorphism_family_weight tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v p b)) + tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * R.complexity_bound_independence_sieve_construction +
              (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ∧
          tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * R.complexity_bound_independence_sieve_construction - (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
            (R.dense_embedding p.1).b (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨supported_by_K_only, hL⟩ := bilinear_estimate_dD_bound.currying_linear_equiv hH β₀ A a K₀ Q cH
  obtain ⟨k', mod_Mprime_lift, hC⟩ := main_structure_spectral_character_approximation.main_inequality_bound_diophantine_approximation_main_10_2 hH 9 1
  obtain ⟨param_bound, hU⟩ := main_structure_spectral_character_approximation.diophantine_approximation_existence_diophantine_approximation_main_10 hH k'
  refine ⟨max (max cF supported_by_K_only) (max mod_Mprime_lift param_bound), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  have hcF : cF ≤ threshold_n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have supported_by_k_3 : supported_by_K_only ≤ threshold_n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_witness_62 : mod_Mprime_lift ≤ threshold_n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hcU : param_bound ≤ threshold_n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨x₁, hx₁⟩ := hF threshold_n hcF scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := hL threshold_n supported_by_k_3 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max x₁ x₂) 3, fun tendsto_to_zero_transverse_tendsto R hx v boolean_component_weight X full_theorem_hypotheses_bundle h_encard_le p hp => ?_⟩
  have hx1 : x₁ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  obtain ⟨homogeneous_lift_valuation_coefficient_matrix_encoding, h_stability, -, -, hadm, local_covering_condition, nezero_conditions, -, -, h_q_in_omega_set, hcard, h_analytic_closure_5⟩ := hx₁ tendsto_to_zero_transverse_tendsto R hx1
  have hflatten := hx₂ tendsto_to_zero_transverse_tendsto R hx2 v boolean_component_weight X full_theorem_hypotheses_bundle h_encard_le p hp
  obtain ⟨hm1, witt_map_eq, h_gamma_bound, h_poly_cond, h_frac_simplify, hsA, h_graded_ring_cond, h_sum_bound_3⟩ := flat_derivative_support_bounds.support_element_bounds R hx3 p hp
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ R.Z := R.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ R.Z := by linarith
  have lam_pow_bound : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).lower_bound_on_M
  have lo_sq_bound : 0 < (R.L' p).Υ := pow_pos (by omega) _
  have hmn : tendsto_to_zero_transverse_tendsto.log_sq_ceiling ≤ (R.L' p).sc.n := by
    show tendsto_to_zero_transverse_tendsto.log_sq_ceiling ≤ R.sc'.n
    rw [R.n'_eq]
    exact Nat.cast_le.mp (witt_map_eq.trans (Nat.le_ceil _))
  have hr : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (witt_map_eq.trans (le_self_pow₀ jac_det_field (by norm_num)))
  have h_degree_bound_31 : R.q' ≤ (R.L' p).top := le_trans (Nat.le_mul_of_pos_right _ lo_sq_bound) (nezero_conditions p).2.2.1
  have h_log_bound_81 : Real.log R.q' ≤ 2 * R.Z ^ 6 := by
    have q_ne_zero_6 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
    have h1 : Real.log R.q' ≤ Real.log ((R.L' p).top : ℝ) :=
      Real.log_le_log q_ne_zero_6 (by exact_mod_cast h_degree_bound_31)
    have h2 : Real.log ((R.L' p).top : ℝ) = (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) := by
      show Real.log (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
      push_cast
      rw [Real.log_pow]
    have h3 : (⌈R.Z ^ 5⌉₊ : ℝ) ≤ 2 * R.Z ^ 5 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ R.Z ^ 5)
      have : (1 : ℝ) ≤ R.Z ^ 5 := one_le_pow₀ jac_det_field
      linarith
    have hP1 : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (le_trans (by norm_num) lam_pow_bound)
    have h4 : Real.log ((R.L' p).P : ℝ) ≤ R.Z := (Real.log_le_self (by positivity)).trans h_poly_cond
    have h5 := mul_le_mul h3 h4 (Real.log_nonneg hP1) (by positivity)
    have reduction_coordinate_height_dichotomy : 2 * R.Z ^ 5 * R.Z = 2 * R.Z ^ 6 := by ring
    linarith
  have h_upsilon_sq_bound : tendsto_to_zero_transverse_tendsto.q * (R.L' p).Υ ≤ (R.L' p).top := by
    have h1 := (nezero_conditions p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      show Real.exp (R.Z ^ 2) ≤ (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ)
      push_cast
      have e1 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ jac_det_field (by norm_num)).trans (Nat.le_ceil _)
      have e2 : Real.exp 1 ≤ ((R.L' p).P : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast lam_pow_bound
        linarith
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.mpr e1
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le e2 _
    exact_mod_cast h1.trans h2
  have h_entropy_bound_12 : (R.L' p).entropy_bound_diophantine_approximation_main_10 (Fin tendsto_to_zero_transverse_tendsto.I) R.q' ≤ (R.L' p).Z ^ 9 := by
    unfold main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10
    rw [Fintype.card_fin]
    have hd : (Fintype.card (R.L' p).w.D : ℝ) ≤ R.Z := main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting.card_le_Z (R.L' p)
    have hlq : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 : (tendsto_to_zero_transverse_tendsto.I : ℝ) * Fintype.card (R.L' p).w.D ≤ R.Z * R.Z :=
      mul_le_mul h_gamma_bound hd (by positivity) (by positivity)
    have h2 := mul_le_mul h1 h_log_bound_81 hlq (by positivity)
    have h3 : R.Z * R.Z * (2 * R.Z ^ 6) = 2 * R.Z ^ 8 := by ring
    have h4 : R.Z ^ 9 = R.Z * R.Z ^ 8 := by ring
    have h5 : 2 * R.Z ^ 8 ≤ R.Z * R.Z ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    show (tendsto_to_zero_transverse_tendsto.I : ℝ) * Fintype.card (R.L' p).w.D * Real.log R.q' ≤ R.Z ^ 9
    linarith
  have hframe : (R.L' p).parameter_constraints_diophantine_approximation_main_10 9 R.index_to_component tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q R.q' X full_theorem_hypotheses_bundle := by
    refine ⟨hm1, witt_map_eq, h_encard_le, ?_, ?_, ?_, h_entropy_bound_12, hadm, local_covering_condition, h_q_in_omega_set, h_upsilon_sq_bound, (nezero_conditions p).2.2.1⟩
    · rw [Fintype.card_fin]
      exact h_gamma_bound.trans (le_self_pow₀ jac_det_field (by norm_num))
    · exact hcard.trans (le_self_pow₀ jac_det_field (by norm_num))
    · exact h_analytic_closure_5.trans (le_self_pow₀ jac_det_field (by norm_num))
  have h_main_implication_2 : ∀ b, bounded_measurable_function.is_pull_family (R.L' p).g tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v p b)) := fun b => (boolean_component_weight p b).2.2.2.1
  have val_approximation : ∀ b, (R.L' p).closeness_condition tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).weighted_step_function (v p b)) := by
    intro b
    obtain ⟨f, hf1, hf2, degree_bound_result⟩ := (boolean_component_weight p b).2.2.2.2
    exact hU (R.L' p) (main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono hcU (R.valid_encoding_conditional p.1 p.2)) tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) (v p b) f hm1 witt_map_eq hmn hr
      hf1 (boolean_component_weight p b).2.2.2.1 hf2 degree_bound_result
  have h_coefficient_upper_bound : ∀ b τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).weighted_step_function (v p b) τ j μ : ℝ) ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 :=
    fun b τ j μ => flat_derivative_support_bounds.scaled_bound_preserved _ h_frac_simplify (boolean_component_weight p b).2.2.1 τ j μ
  have log_height_sum_nonneg : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (homogeneous_lift_valuation_coefficient_matrix_encoding p (R.index_to_component k)).nonneg ⟨k, rfl⟩ τ u
  have h_s_le_bound : ∀ k τ u, R.S k τ u ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by
    intro k τ u
    have hsum := h_stability p (R.index_to_component k) τ u
    have opaque_X_property_from_group_data : k ∈ Finset.univ.filter (fun k' => R.index_to_component k' = R.index_to_component k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hnn : ∀ i : ℕ, ∀ k' ∈ Finset.univ.filter (fun k' => R.index_to_component k' = R.index_to_component k),
        0 ≤ R.S k' ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)) :=
      fun i k' hk' => (homogeneous_lift_valuation_coefficient_matrix_encoding p (R.index_to_component k)).nonneg ⟨k', (Finset.mem_filter.mp hk').2⟩ _ _
    have h1 := Finset.single_le_sum
      (f := fun k' => R.S k' ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ (0 : ℕ) * τ) (u + ((0 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (hnn 0) opaque_X_property_from_group_data
    have h2 := Finset.single_le_sum
      (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.index_to_component k' = R.index_to_component k),
        R.S k' ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (fun i _ => Finset.sum_nonneg (hnn i))
      (Finset.mem_range.mpr (Nat.succ_pos _) : 0 ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1))
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1 h2
    linarith
  have h_deriv_ne : ∀ k τ j, (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := fun k τ j =>
    flat_derivative_support_bounds.flat_bounded_by_n _ (log_height_sum_nonneg k)
      (fun τ u => (h_s_le_bound k τ u).trans (by linarith [(Nat.cast_nonneg tendsto_to_zero_transverse_tendsto.log_sq_ceiling : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling)])) τ j
  have hfdisj : ∀ k k', k ≠ k' → R.index_to_component k = R.index_to_component k' → ∀ τ j,
      (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j ≠ 0 → (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k') τ j = 0 :=
    fun k k' kernel_nonzero_2 hb τ j hf => flat_derivative_support_bounds.flat_support_separated _ (log_height_sum_nonneg k')
      (fun τ u => (homogeneous_lift_valuation_coefficient_matrix_encoding p (R.index_to_component k)).disjoint_spans_preserved ⟨k, rfl⟩ ⟨k', hb.symm⟩ τ u
        (fun h => kernel_nonzero_2 (congrArg Subtype.val h))) τ j hf
  have v_le_bound_expr := hC (R.L' p) (main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono h_witness_62 (R.valid_encoding_conditional p.1 p.2)) R.index_to_component tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q R.q' X full_theorem_hypotheses_bundle hframe
    (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) (fun b => (R.L' p).weighted_step_function (v p b)) (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) h_main_implication_2 val_approximation
    (flat_derivative_support_bounds.implies_flat_derivative_support_bounds _ (nezero_conditions p).1) (nezero_conditions p).2.1 hr h_coefficient_upper_bound hsA h_graded_ring_cond
    (fun k => (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) h_deriv_ne hfdisj
  have hI0 : 0 ≤ (tendsto_to_zero_transverse_tendsto.I : ℝ) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_frac_simplify.le) (Real.rpow_nonneg (by linarith) _)
  refine ⟨?_, ?_⟩
  · have cross_product_proportionality : (R.dense_embedding p.1).b
        ((haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
          span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) ⊞₂
          R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
        ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) ≤
        ∑ b, ((R.L' p).A : ℝ) * automorphism_family_weight tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v p b)) + tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * R.complexity_bound_independence_sieve_construction +
          (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ := v_le_bound_expr.1
    linarith
  · have graded_eigenvector_fixed : tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * R.complexity_bound_independence_sieve_construction - (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤
        (R.dense_embedding p.1).b (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) := v_le_bound_expr.2
    linarith

end spectral_character_approximation.bilinear_form_lower_bound

end
