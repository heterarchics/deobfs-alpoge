module

public import Proofs.component_vector_construction
public import Proofs.large_param_existence_2

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2.exponential_interval_and_sieve_properties

theorem exp_inequality_iff {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-y) < a₀ * Real.exp (-x) ↔ x < y := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    have : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha

theorem exp_ineq_iff_le {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-x) ≤ a₀ * Real.exp (-y) ↔ y ≤ x := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_le.mp hc
    have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    have := mul_lt_mul_of_pos_left this ha
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

theorem exp_interval_membership_iff {a₀ η x : ℝ} (ha : 0 < a₀) (M : ℝ) (t : ℕ) :
    a₀ * Real.exp (-x) ∈ Set.Ioc (a₀ * Real.exp (-(M * η)) * Real.exp (t * η))
      (a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η)) ↔
      (M - t - 1) * η ≤ x ∧ x < (M - t) * η := by
  have e1 : a₀ * Real.exp (-(M * η)) * Real.exp (t * η) = a₀ * Real.exp (-((M - t) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η) = a₀ * Real.exp (-((M - t - 1) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Set.mem_Ioc, e1, e2, exp_inequality_iff ha, exp_ineq_iff_le ha]
  exact and_comm

theorem exp_interval_floor_iff {a₀ η μ : ℝ} (ha : 0 < a₀) (hη : 0 < η) (hμ : 0 < μ) (M : ℤ) (t : ℕ) :
    μ ∈ Set.Ioc (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp (t * η))
        (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp ((t + 1) * η)) ↔
      ⌊Real.log (a₀ / μ) / η⌋ = M - t - 1 := by
  have mu_exp_bound : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
    have := ha.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
    field_simp
  have h := exp_interval_membership_iff (x := Real.log (a₀ / μ)) (η := η) ha (M : ℝ) t
  rw [mu_exp_bound] at h
  rw [h, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem sieve_field_nonnegativity {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (b : Fin tendsto_to_zero_transverse_tendsto.I)
    (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ tendsto_to_zero_transverse_tendsto.field_access b τ u := by
  unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold stepped_function_value
  split_ifs <;> positivity

theorem existence_of_bounded_element_exponential_interval_and_sieve_properties :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ bi : Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index, ∃ g : Parameters, tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 ≤ g.β ∧ g.β ≤ tendsto_to_zero_transverse_tendsto.a₀ / R.q₀ ∧
      (g.K : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 12) ∧ Real.exp (g.K * g.η) ≤ 2 ∧
      bounded_measurable_function.is_pull_family g tendsto_to_zero_transverse_tendsto.sc.n (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max x₁ 8, fun tendsto_to_zero_transverse_tendsto R hx bi => ?_⟩
  have h_x_le_pow8 : (8 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, h_main_2, -⟩ := hx₁ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hT : (100 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (by positivity) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have ha₀ : 0 < tendsto_to_zero_transverse_tendsto.a₀ := by unfold sieve_data_spectral_character_approximation.a₀; positivity
  have h_cc_nonzero : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.h_m0_pos
  have rational_in_zmultiples_implies_zero : 0 < R.rescaled_eta := by unfold full_sieve_construction.rescaled_eta; positivity
  have h_setoid_ker_bound : R.rescaled_eta ≤ 1 / 50 := by
    unfold full_sieve_construction.rescaled_eta
    exact (div_le_self h_cc_nonzero.le hM).trans tendsto_to_zero_transverse_tendsto.eta_bound_7
  have h_eq_rep : R.rescaled_eta ≤ 1 / 10 := by linarith
  obtain ⟨h_w_nonneg_2, h_kronecker_delta_lt_one⟩ := step_size_positive_and_log_bound rational_in_zmultiples_implies_zero h_eq_rep
  have h_poly_eval_zero : (0 : ℝ) < grid_count_param R.rescaled_eta := by exact_mod_cast h_w_nonneg_2
  have h_nat_between : tendsto_to_zero_transverse_tendsto.x ≤ R.q₀ := by
    have h1 : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have ha := R.a_nonneg
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg cH)
      linarith
    calc tendsto_to_zero_transverse_tendsto.x = tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 h1
      _ ≤ R.q₀ := R.analytic_closure_bound
  have zero_character_bounded_denominator : (0 : ℝ) < R.q₀ := by linarith
  have hL2 : 2 ≤ R.log_q_zero := by
    unfold full_sieve_construction.log_q_zero
    have z_sub_x_ne_zero : Real.log 8 ≤ Real.log R.q₀ := Real.log_le_log (by norm_num) (by linarith)
    have h_cube_lower_bound : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have h_log_two_nonneg := Real.log_two_lt_d9
  have h_index_lt_chain : ((bi.2 : ℕ) : ℝ) + 1 ≤ R.chain_module_at_index := by exact_mod_cast bi.2.isLt
  have hpc : (R.chain_module_at_index : ℝ) * (R.rescaled_eta * grid_count_param R.rescaled_eta) ≤ R.log_q_zero + 2 * Real.log 2 := by
    have hm : 0 < R.rescaled_eta * grid_count_param R.rescaled_eta := mul_pos rational_in_zmultiples_implies_zero h_poly_eval_zero
    have hc := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ R.log_q_zero) hm.le)
    have h_chain_module_val : (R.chain_module_at_index : ℝ) = ⌈R.log_q_zero / (R.rescaled_eta * grid_count_param R.rescaled_eta)⌉₊ + 1 := by
      unfold full_sieve_construction.chain_module_at_index grid_index_bound
      push_cast
      ring
    rw [h_chain_module_val]
    have h1 : ((⌈R.log_q_zero / (R.rescaled_eta * grid_count_param R.rescaled_eta)⌉₊ : ℝ) + 1) * (R.rescaled_eta * grid_count_param R.rescaled_eta) ≤
        (R.log_q_zero / (R.rescaled_eta * grid_count_param R.rescaled_eta) + 2) * (R.rescaled_eta * grid_count_param R.rescaled_eta) :=
      mul_le_mul_of_nonneg_right (by linarith) hm.le
    rw [add_mul (R.log_q_zero / (R.rescaled_eta * grid_count_param R.rescaled_eta)), div_mul_cancel₀ _ hm.ne'] at h1
    linarith
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℤ, M = ⌈R.log_q_zero / R.rescaled_eta⌉ + ((bi.2 : ℕ) + 1) * (grid_count_param R.rescaled_eta : ℤ) := ⟨_, rfl⟩
  have from_membership : R.log_q_zero ≤ (⌈R.log_q_zero / R.rescaled_eta⌉ : ℝ) * R.rescaled_eta := (div_le_iff₀ rational_in_zmultiples_implies_zero).mp (Int.le_ceil _)
  have transfer_prop_a : (⌈R.log_q_zero / R.rescaled_eta⌉ : ℝ) * R.rescaled_eta < R.log_q_zero + R.rescaled_eta := by
    have := Int.ceil_lt_add_one (R.log_q_zero / R.rescaled_eta)
    have h := mul_lt_mul_of_pos_right this rational_in_zmultiples_implies_zero
    rwa [add_mul, div_mul_cancel₀ _ rational_in_zmultiples_implies_zero.ne', one_mul] at h
  have combined_geometry_hyp : (M : ℝ) * R.rescaled_eta =
      (⌈R.log_q_zero / R.rescaled_eta⌉ : ℝ) * R.rescaled_eta + (((bi.2 : ℕ) : ℝ) + 1) * (R.rescaled_eta * grid_count_param R.rescaled_eta) := by
    rw [matrix_def_proof]
    push_cast
    ring
  have hcol : (((bi.2 : ℕ) : ℝ) + 1) * (R.rescaled_eta * grid_count_param R.rescaled_eta) ≤ R.chain_module_at_index * (R.rescaled_eta * grid_count_param R.rescaled_eta) :=
    mul_le_mul_of_nonneg_right h_index_lt_chain (mul_pos rational_in_zmultiples_implies_zero h_poly_eval_zero).le
  have h_col_exists : 0 ≤ (((bi.2 : ℕ) : ℝ) + 1) * (R.rescaled_eta * grid_count_param R.rescaled_eta) := by positivity
  have fourier_parity : R.log_q_zero ≤ (M : ℝ) * R.rescaled_eta := by linarith
  have implies_euclidean_plane : (M : ℝ) * R.rescaled_eta ≤ 3 * R.log_q_zero := by linarith
  have prime_factor_result : 0 < tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (-((M : ℝ) * R.rescaled_eta)) := mul_pos ha₀ (Real.exp_pos _)
  refine ⟨⟨tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (-((M : ℝ) * R.rescaled_eta)), R.rescaled_eta, grid_count_param R.rescaled_eta, prime_factor_result, rational_in_zmultiples_implies_zero, h_setoid_ker_bound⟩, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hq3 : (R.q₀ : ℝ) ^ 3 = Real.exp (3 * R.log_q_zero) := by
      unfold full_sieve_construction.log_q_zero
      rw [show (3 : ℝ) * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log zero_character_bounded_denominator]
    show tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 ≤ tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (-((M : ℝ) * R.rescaled_eta))
    rw [hq3, div_eq_mul_inv, ← Real.exp_neg, exp_ineq_iff_le ha₀]
    exact implies_euclidean_plane
  ·
    have integral_valued_implies_bounded_denominator : (R.q₀ : ℝ) = Real.exp R.log_q_zero := by unfold full_sieve_construction.log_q_zero; rw [Real.exp_log zero_character_bounded_denominator]
    show tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (-((M : ℝ) * R.rescaled_eta)) ≤ tendsto_to_zero_transverse_tendsto.a₀ / R.q₀
    rw [integral_valued_implies_bounded_denominator, div_eq_mul_inv, ← Real.exp_neg, exp_ineq_iff_le ha₀]
    exact fourier_parity
  ·
    show (grid_count_param R.rescaled_eta : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 12)
    have implies_sum_bounds : (grid_count_param R.rescaled_eta : ℝ) ≤ Real.log 2 / R.rescaled_eta :=
      Nat.floor_le (div_nonneg (Real.log_nonneg one_le_two) rational_in_zmultiples_implies_zero.le)
    have inv_decomp_hypotheses : Real.log 2 / R.rescaled_eta ≤ 1 / R.rescaled_eta := div_le_div_of_nonneg_right (by linarith) rational_in_zmultiples_implies_zero.le
    have hxa : (tendsto_to_zero_transverse_tendsto.x ^ (a + 7))⁻¹ ≤ R.rescaled_eta := by
      have h1 : tendsto_to_zero_transverse_tendsto.x ^ (-a) * tendsto_to_zero_transverse_tendsto.x ^ (-7 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.η * tendsto_to_zero_transverse_tendsto.x ^ (-7 : ℝ) :=
        mul_le_mul_of_nonneg_right tendsto_to_zero_transverse_tendsto.eta_lower_bound_2 (by positivity)
      have h2 : tendsto_to_zero_transverse_tendsto.x ^ (-a) * tendsto_to_zero_transverse_tendsto.x ^ (-7 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ (a + 7))⁻¹ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
        ring_nf
      have h3 := R.h_eta_bound_5
      unfold full_sieve_construction.rescaled_eta
      linarith
    have hinv : 1 / R.rescaled_eta ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 7) := by
      rw [one_div]
      exact (inv_le_comm₀ (by positivity) rational_in_zmultiples_implies_zero).mp hxa
    have hmono : tendsto_to_zero_transverse_tendsto.x ^ (a + 7) ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  ·
    show Real.exp ((grid_count_param R.rescaled_eta : ℝ) * R.rescaled_eta) ≤ 2
    calc Real.exp ((grid_count_param R.rescaled_eta : ℝ) * R.rescaled_eta) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  ·
    have h_s_le_bound : ∀ τ u, R.S (.inr bi) τ u ≤ tendsto_to_zero_transverse_tendsto.sc.n := by
      intro τ u
      show indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ u ≤ tendsto_to_zero_transverse_tendsto.sc.n
      unfold indexed_windowed_function
      split_ifs
      · exact windowed_le_n (fun τ u => sieve_field_nonnegativity tendsto_to_zero_transverse_tendsto bi.1 τ u) τ u
      · exact Nat.cast_nonneg _
    intro τ
    obtain ⟨-, -, g', -, -, h_finite_mem⟩ := h_main_2 (.inr bi)
    obtain ⟨⟨hmeas, hbdd, hanti, -⟩, -, -⟩ := h_finite_mem τ
    refine ⟨⟨hmeas, hbdd, hanti, fun m hm => ?_⟩, ⟨fun d t ht μ hμ μ' hμ' => ?_, fun d μ hoff => ?_⟩, ?_⟩
    ·
      funext μ
      show indicator_def tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi) τ) m μ = 0
      unfold indicator_def
      rw [ite_eq_right_iff]
      rintro ⟨-, hlt⟩
      exfalso
      have h1 := h_s_le_bound τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ))
      have h2 : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    ·
      have mu_pos : 0 < μ := lt_trans (mul_pos prime_factor_result (Real.exp_pos _)) hμ.1
      have mu_prime_pos : 0 < μ' := lt_trans (mul_pos prime_factor_result (Real.exp_pos _)) hμ'.1
      have hc := (exp_interval_floor_iff ha₀ rational_in_zmultiples_implies_zero mu_pos M t).mp hμ
      have hc' := (exp_interval_floor_iff ha₀ rational_in_zmultiples_implies_zero mu_prime_pos M t).mp hμ'
      have reduce_polynomial_identity_to_S := component_regularity (L := R.log_q_zero) (n := tendsto_to_zero_transverse_tendsto.sc.n) (F := tendsto_to_zero_transverse_tendsto.field_access bi.1) rational_in_zmultiples_implies_zero (bi.2 : ℕ) τ
      have e1 : R.S (.inr bi) τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) = R.S (.inr bi) τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ')) := by
        show indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) =
          indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ'))
        rw [reduce_polynomial_identity_to_S (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)), reduce_polynomial_identity_to_S (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ')), hc, hc']
      show indicator_def tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi) τ) d μ = indicator_def tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi) τ) d μ'
      unfold indicator_def
      rw [e1]
      simp only [mu_pos, mu_prime_pos, true_and]
    ·
      show indicator_def tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi) τ) d μ = 0
      unfold indicator_def
      rw [ite_eq_right_iff]
      rintro ⟨mu_pos, hlt⟩
      exfalso
      have kernel_nonzero_2 : R.S (.inr bi) τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) ≠ 0 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        intro h0
        rw [h0] at hlt
        linarith
      have opaque_X_property_from_group_data : ((⌈R.log_q_zero / R.rescaled_eta⌉ : ℝ) + ((bi.2 : ℕ) : ℝ) * grid_count_param R.rescaled_eta) * R.rescaled_eta ≤
            Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ) ∧
          Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ) < ((⌈R.log_q_zero / R.rescaled_eta⌉ : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * grid_count_param R.rescaled_eta) * R.rescaled_eta := by
        by_contra hcon
        apply kernel_nonzero_2
        apply component_vanishing_outside_interval rational_in_zmultiples_implies_zero h_eq_rep
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl (not_le.mp h)
        · exact Or.inr (not_lt.mp h)
      obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ) / R.rescaled_eta⌋ := ⟨_, rfl⟩
      have hN1 : ⌈R.log_q_zero / R.rescaled_eta⌉ + ((bi.2 : ℕ) : ℤ) * (grid_count_param R.rescaled_eta : ℤ) ≤ N := by
        rw [hN, Int.le_floor, le_div_iff₀ rational_in_zmultiples_implies_zero]
        push_cast
        exact opaque_X_property_from_group_data.1
      have hN2 : N < M := by
        rw [hN, Int.floor_lt, div_lt_iff₀ rational_in_zmultiples_implies_zero, matrix_def_proof]
        push_cast
        exact opaque_X_property_from_group_data.2
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = M - 1 - N := ⟨(M - 1 - N).toNat, Int.toNat_of_nonneg (by omega)⟩
      have weighted_sum_bound_sieve_approximation_implications : t < grid_count_param R.rescaled_eta := by
        have : (t : ℤ) < (grid_count_param R.rescaled_eta : ℤ) := by rw [ht, matrix_def_proof]; linarith
        exact_mod_cast this
      have hmem : μ ∈ Set.Ioc (tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (-((M : ℝ) * R.rescaled_eta)) * Real.exp (t * R.rescaled_eta))
          (tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (-((M : ℝ) * R.rescaled_eta)) * Real.exp ((t + 1) * R.rescaled_eta)) := by
        rw [exp_interval_floor_iff ha₀ rational_in_zmultiples_implies_zero mu_pos M t, ← hN]
        omega
      exact hoff t weighted_sum_bound_sieve_approximation_implications hmem
    ·
      intro k μ
      show indicator_def tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi) τ) k μ ≤ 1
      unfold indicator_def
      split_ifs <;> simp

end rational_approximation_existence_2.exponential_interval_and_sieve_properties

end spectral_character_approximation
