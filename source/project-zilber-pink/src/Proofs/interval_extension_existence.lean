module
public import Proofs.interpolation_swap_structure
public import Proofs.galois_twist_approximation
public import Proofs.mono_parameter_witness
public import Proofs.frobenius_ideal_structure
public import Proofs.fintype_injectivity_bound
public import Proofs.field_parameter_bounds
public import Proofs.rational_weight_disjoint

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace field_parameter_bounds_and_existence

theorem existence_of_interval_extension_sigma_or_id (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi')
      (sigma_or_identity : L ≃ₐ[ℚ] L), (sigma_or_identity = σ ∨ sigma_or_identity = 1) → is_trivial_section (g := g) a x y sigma_or_identity lo hi →
      hi ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 → ∀ w_upper : ℝ, g.β ≤ w_upper → w_upper ≤ lo' → lo ≤ lo' →
      hi' ≤ w_upper * prime_power_exponent p → hi' ≤ hi * prime_power_exponent p →
    ∃ shift_le_out : swap_structure I sigma_or_identity, shift_le_out.D.lo = lo ∧ shift_le_out.D.hi = hi ∧ shift_le_out.E.lo = w_upper ∧ shift_le_out.E.hi = hi' := by
  obtain ⟨c₂, hc₂, hR⟩ := existence_of_large_enough_witness hH
  refine ⟨c₂, hc₂, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I sigma_or_identity h_unitary h_identity_fixes_period hD w_upper
    beta_pos_2 h_le_trans hlo fourier_parity implies_euclidean_plane
  have norm_inv_two_complex_le_one : 2 ≤ c := by omega
  obtain ⟨hΓ, h_q_plus_one_bound, pair_second_component, q_pow_ten_ge_two⟩ := field_parameter_bounds K
  have h_hundred_le : (100 : ℝ) ≤ r_val := K.h_lower_bound_17
  have one_le_bound : (1 : ℝ) ≤ r_val := by linarith
  have h_indep_family_2 : r_val ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ one_le_bound (by norm_num)
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have iterated_tower_bounds_3 : (2 : ℝ) ≤ sc.T := by linarith
  have hβ : 0 < g.β := g.beta_pos_x
  have h_lo_nonneg_2 : 0 < lo := lt_of_lt_of_le hβ I.lower_endpoint_bound
  have h_beta_pos : 0 < w_upper := lt_of_lt_of_le hβ beta_pos_2
  have h_t_squared : sc.T ^ 2 = r_val ^ 60 := by rw [K.T_eq, ← pow_mul]
  have h_hi_le_g_beta_t_sq : hi ≤ g.β * sc.T ^ 2 := by
    calc hi ≤ g.β * r_val ^ 2 := I.upper_bound_epsilon_bound_formulas_2
      _ ≤ g.β * r_val ^ 60 := by gcongr <;> first | exact one_le_bound | norm_num
      _ = g.β * sc.T ^ 2 := by rw [h_t_squared]
  have hi_le_g_t_sq : hi' ≤ g.β * sc.T ^ 2 := by
    calc hi' ≤ hi * prime_power_exponent p := implies_euclidean_plane
      _ ≤ (g.β * r_val ^ 2) * r_val := by
          gcongr <;> first | exact I.upper_bound_epsilon_bound_formulas_2 | exact pair_second_component | linarith [I.lo_le] | linarith
      _ = g.β * r_val ^ 3 := by ring
      _ ≤ g.β * r_val ^ 60 := by gcongr <;> first | exact one_le_bound | norm_num
      _ = g.β * sc.T ^ 2 := by rw [h_t_squared]
  have h12 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
    have : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) iterated_tower_bounds_3
    linarith
  have conductor_nonneg : (0 : ℝ) ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p := by positivity
  obtain ⟨C, const_in_poly_filtration, discriminant_of_z, c₀, ul, unit_in_jacobson_radical_criterion, hcard, card_bound_6, finrank_eq_card_2, hτ, h_coeff_bound_2⟩ := exists_fintype_with_injectivity_and_house_bound K
  have h_card_bound_31 : (Fintype.card C : ℝ) = (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p := by rw [card_bound_6]; push_cast; rfl
  have h_scaled_bound_16 : (algebraic_closure_Q_in_C y : ℝ) * sc.T ^ c ≤ algebraic_closure_Q_in_C x :=
    le_trans (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) I.ratio
  have beta_in_t : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right hβ.le (one_le_pow₀ analytic_approx_3)
  obtain ⟨signed_divisors, h_weighted_bound_5⟩ := swap_decomposition_construction.swap_construction K (c := c) hcF norm_inv_two_complex_le_one I.ok (by linarith [I.card]) I.equiv_extension_preserves_injectivity I.hxy h_scaled_bound_16 sigma_or_identity
    le_rfl beta_in_t (ordering_from_gap_condition h_identity_fixes_period) (gap_bound_from_condition h_identity_fixes_period analytic_approx_3 I.lower_endpoint_bound le_rfl (Or.inr rfl)) (equality_away_from_tau h_identity_fixes_period)
  have h_param_conditions : signed_divisors.parameter_conditions lo hi := interval_bound_from_condition h_weighted_bound_5 h_identity_fixes_period
  have ratio_card_bound : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ h_lo_nonneg_2, h_card_bound_31]
    calc hi ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 := hD
      _ = (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * (1 / 2) * lo := by ring
      _ ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * (1 - 1 / sc.T) * lo := by gcongr
  have h_tau_eq_sigma_or_one : signed_divisors.τ = σ ∨ signed_divisors.τ = 1 := by rw [h_weighted_bound_5.1]; exact h_unitary
  obtain ⟨D, h_composite_result, -, h_delta_bound_10, h_d_bound, divisibility_cond, obtain_last_component⟩ := hR c hc w sc g K.jacobian_u_bound_exp (composite_structure x y) (dependent_type_on_complement w algebraic_closure_Q_in_C x y)
    (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y) signed_divisors ∅ (by simp) p lo hi I.lower_endpoint_bound I.lo_le h_hi_le_g_beta_t_sq h_param_conditions C ratio_card_bound c₀ ul unit_in_jacobson_radical_criterion
    hcard finrank_eq_card_2 (hτ _ h_tau_eq_sigma_or_one).1 (hτ _ h_tau_eq_sigma_or_one).2 h_coeff_bound_2
  obtain ⟨zero_locus_property, hSE, bounded_elem_prop⟩ := existence_of_bounded_element_field_parameter_bounds_and_existence K hcF norm_inv_two_complex_le_one I hlo
  have h_param_conditions_2 : zero_locus_property.parameter_conditions w_upper hi' := fun m μ hm => ⟨le_trans h_le_trans (bounded_elem_prop m μ hm).1, (bounded_elem_prop m μ hm).2⟩
  have h_lo_le_hi : lo' ≤ hi' := lo_le_hi K I
  have h_ratio_bound_7 : hi' / w_upper ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ h_beta_pos, h_card_bound_31]
    calc hi' ≤ w_upper * prime_power_exponent p := fourier_parity
      _ ≤ w_upper * ((prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p / 2) := by gcongr; linarith
      _ = (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * (1 / 2) * w_upper := by ring
      _ ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * (1 - 1 / sc.T) * w_upper := by gcongr
  have e_le_tau_pow : zero_locus_property.τ = σ ∨ zero_locus_property.τ = 1 := by rw [hSE.1]; exact Or.inl rfl
  obtain ⟨E, h_e_2, -, h_exists_27, h_result_17, h_result_19, coeff_substitution⟩ := hR c hc w sc g K.jacobian_u_bound_exp (composite_structure x y) (dependent_type_on_complement w algebraic_closure_Q_in_C x y)
    (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y) zero_locus_property ∅ (by simp) p w_upper hi' beta_pos_2 (le_trans h_le_trans h_lo_le_hi) hi_le_g_t_sq h_param_conditions_2 C
    h_ratio_bound_7 c₀ ul unit_in_jacobson_radical_criterion hcard finrank_eq_card_2 (hτ _ e_le_tau_pow).1 (hτ _ e_le_tau_pow).2 h_coeff_bound_2
  obtain ⟨good_tuple_approx, existence_special_eigenvector, hz⟩ := K.good ν algebraic_closure_Q_in_C pos I.curve_exponent_enumeration_injective (K.weak_norm_gives_coverage fun α => I.ok.2 (pos α))
  have coeff_zero_injective : Function.Injective (Function.update pos α₀ y) := by
    intro u v huv
    by_cases hu : u = α₀ <;> by_cases boolean_component_weight : v = α₀
    · rw [hu, boolean_component_weight]
    · subst hu
      rw [Function.update_self, Function.update_of_ne boolean_component_weight] at huv
      exact absurd ⟨v, huv.symm⟩ I.y_not_in_range
    · subst boolean_component_weight
      rw [Function.update_self, Function.update_of_ne hu] at huv
      exact absurd ⟨u, huv⟩ I.y_not_in_range
    · rw [Function.update_of_ne hu, Function.update_of_ne boolean_component_weight] at huv
      exact I.curve_exponent_enumeration_injective huv
  obtain ⟨swap_field, h_witt_cond, hz'⟩ := K.good ν algebraic_closure_Q_in_C (Function.update pos α₀ y) coeff_zero_injective (K.weak_norm_gives_coverage fun α => I.ok.2 _)
  let shift_le_out : swap_structure I sigma_or_identity :=
    { C := C
      card_eq_degree_pow_conductor := card_bound_6
      D := D
      hD := by rw [h_composite_result]; exact h_weighted_bound_5
      E := E
      hE := by rw [h_e_2]; exact hSE
      c0_eq := by rw [h_result_19, divisibility_cond]
      term_mpxtrk := by rw [coeff_substitution, obtain_last_component]
      good_tuple_approx := good_tuple_approx
      proper_analytic_action := existence_special_eigenvector
      neg_pos_vanishes := hz
      swap_field := swap_field
      swap_structure_field := h_witt_cond
      field_galois_swap_zero := hz' }
  exact ⟨shift_le_out, h_delta_bound_10, h_d_bound, h_exists_27, h_result_17⟩

end field_parameter_bounds_and_existence

theorem existence_of_interval_extension_sigma (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'),
      is_trivial_section (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * prime_power_exponent p →
      hi * prime_power_exponent p ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 →
    ∃ shift_le_out : swap_structure I σ, shift_le_out.D.lo = lo ∧ shift_le_out.D.hi = hi ∧ shift_le_out.E.lo = Real.exp g.η * hi ∧ shift_le_out.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := field_parameter_bounds_and_existence.existence_of_interval_extension_sigma_or_id hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I h_identity_fixes_period h1 h2 h3
  obtain ⟨-, h_q_plus_one_bound, -, -⟩ := field_parameter_bounds_and_existence.field_parameter_bounds K
  have hβ : 0 < g.β := g.beta_pos_x
  have h_lo_nonneg_2 : 0 < lo := lt_of_lt_of_le hβ I.lower_endpoint_bound
  have h_ratio_nonneg : 0 < hi := lt_of_lt_of_le h_lo_nonneg_2 I.lo_le
  have hη : 0 < g.η := g.h_eta_pos_3
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have one_lt_e : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hee : Real.exp g.η * Real.exp (-g.η) = 1 := by rw [← Real.exp_add]; simp
  have h_pos_15 : 0 < lo' := by
    by_contra hn
    push_neg at hn
    have : Real.exp (-g.η) * lo' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
    linarith
  have h_le_mul_2 : hi ≤ hi * prime_power_exponent p := le_mul_of_one_le_right h_ratio_nonneg.le h_q_plus_one_bound
  have slope_eq_lambda : Real.exp g.η * hi ≤ lo' := by
    calc Real.exp g.η * hi ≤ Real.exp g.η * (Real.exp (-g.η) * lo') := by gcongr
      _ = lo' := by rw [← mul_assoc, hee, one_mul]
  refine H c hc cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I σ (Or.inl rfl) h_identity_fixes_period
    (le_trans h_le_mul_2 h3) (Real.exp g.η * hi) ?_ slope_eq_lambda ?_ ?_ h2
  · calc g.β ≤ hi := le_trans I.lower_endpoint_bound I.lo_le
      _ ≤ Real.exp g.η * hi := le_mul_of_one_le_left h_ratio_nonneg.le he1
  · calc lo ≤ hi := I.lo_le
      _ ≤ Real.exp (-g.η) * lo' := h1
      _ ≤ lo' := mul_le_of_le_one_left h_pos_15.le one_lt_e
  · calc hi' ≤ hi * prime_power_exponent p := h2
      _ ≤ Real.exp g.η * hi * prime_power_exponent p := by gcongr; exact le_mul_of_one_le_left h_ratio_nonneg.le he1

theorem existence_of_interval_extension_identity (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'),
      is_trivial_section (g := g) a x y 1 lo hi → lo ≤ lo' → prime_power_exponent p * hi ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * prime_power_exponent p →
    ∃ shift_le_out : swap_structure I 1, shift_le_out.D.lo = lo ∧ shift_le_out.D.hi = hi ∧ shift_le_out.E.lo = lo' ∧ shift_le_out.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := field_parameter_bounds_and_existence.existence_of_interval_extension_sigma_or_id hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I h_identity_fixes_period h1 h2 h3
  obtain ⟨-, h_q_plus_one_bound, -, -⟩ := field_parameter_bounds_and_existence.field_parameter_bounds K
  have hβ : 0 < g.β := g.beta_pos_x
  have h_lo_nonneg_2 : 0 < lo := lt_of_lt_of_le hβ I.lower_endpoint_bound
  have h_ratio_nonneg : 0 < hi := lt_of_lt_of_le h_lo_nonneg_2 I.lo_le
  have h_log_height_nonneg_2 : 0 ≤ prime_power_exponent p := by linarith
  have one_lt_e : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [g.h_eta_pos_3])
  have h_exponent_bound : hi' ≤ lo * prime_power_exponent p := by
    calc hi' ≤ Real.exp (-g.η) * lo * prime_power_exponent p := h3
      _ ≤ 1 * lo * prime_power_exponent p := by gcongr
      _ = lo * prime_power_exponent p := by ring
  refine H c hc cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I 1 (Or.inr rfl) h_identity_fixes_period
    (le_trans (le_mul_of_one_le_left h_ratio_nonneg.le h_q_plus_one_bound) h2) lo' (le_trans I.lower_endpoint_bound h1) le_rfl h1 ?_ ?_
  · exact le_trans h_exponent_bound (by gcongr)
  · exact le_trans h_exponent_bound (by gcongr; exact I.lo_le)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
