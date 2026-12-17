module

public import Proofs.lattice_error_bounds
public import Proofs.step_function_evaluation
public import Proofs.binomial_triangular_matrix
public import Proofs.cone_approximation_sieve
public import Proofs.additive_combinatorics_sieve_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_involution_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem inverse_pair_left {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    cone_evaluation_bounds.binomial_power_matrix (-s) (cone_evaluation_bounds.binomial_power_matrix s Z) = Z := by
  unfold cone_evaluation_bounds.binomial_power_matrix
  rw [Matrix.mulVec_mulVec, cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, neg_add_cancel, cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]

theorem inverse_pair_right {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    cone_evaluation_bounds.binomial_power_matrix s (cone_evaluation_bounds.binomial_power_matrix (-s) Z) = Z := by
  unfold cone_evaluation_bounds.binomial_power_matrix
  rw [Matrix.mulVec_mulVec, cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, add_neg_cancel, cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]

theorem S_bounded_by_one (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) : grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ ≤ 1 := by
  simp only [grid_function_type.iterative_join, grid_function_type.exists_J_prime_halved]
  split_ifs <;> simp

theorem nonzero_coefficient_index_bounds {β₀ η h : ℝ} {n : ℕ} {g : ℤ → ℕ} (hg : bounded_frequency_condition_spectral_character_approximation β₀ η n g) (hη : 0 < η) (hh : 0 < h)
    (k' : ℕ) {j : ℕ} {μ : ℝ} (kernel_nonzero_2 : grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => g k - k') h η j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  simp only [grid_function_type.iterative_join, grid_function_type.exists_J_prime_halved] at kernel_nonzero_2
  by_cases hμ : 0 < μ
  swap
  · rw [if_neg hμ] at kernel_nonzero_2
    exact absurd rfl kernel_nonzero_2
  rw [if_pos hμ] at kernel_nonzero_2
  set x := Real.log (μ / h) / η with hx
  set k : ℤ := ⌈x⌉ - 1 with hk
  by_cases hj : j < g k - k'
  swap
  · rw [if_neg hj] at kernel_nonzero_2
    exact absurd rfl kernel_nonzero_2
  have hgk : g k ≠ 0 := by omega
  obtain ⟨transition_matrix_existence, h_k_eq_beta⟩ := hg.2 k hgk
  have hgn := hg.1 k
  have hx0 : 0 < x := Int.one_le_ceil_iff.1 (by omega)
  have hx1 : x ≤ (k : ℝ) + 1 := by
    have h1 := Int.le_ceil x
    have h2 : ((⌈x⌉ : ℤ) : ℝ) = (k : ℝ) + 1 := by rw [hk]; push_cast; ring
    linarith
  have obtain_component : 0 < μ / h := div_pos hμ hh
  have rank_subset_le : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  have h_last_bound_3 : 0 < Real.log (μ / h) := by rw [rank_subset_le]; exact mul_pos hx0 hη
  have l_ne_one : Real.log (μ / h) ≤ β₀ := by
    have := mul_le_mul_of_nonneg_right hx1 hη.le
    rw [rank_subset_le]
    linarith
  have he := Real.exp_log obtain_component
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : 1 < μ / h := by
      rw [← he, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 h_last_bound_3
    exact (one_lt_div hh).1 h1
  · have h1 : μ / h ≤ Real.exp β₀ := by
      rw [← he]
      exact Real.exp_le_exp.2 l_ne_one
    rw [div_le_iff₀ hh] at h1
    linarith

theorem support_finite_window {β₀ η : ℝ} {n m : ℕ} {g : ℤ → ℕ} (hg : bounded_frequency_condition_spectral_character_approximation β₀ η n g) (hη : 0 < η) (hnm : n ≤ m)
    (k' : ℕ) : (grid_function_type.exists_J_prime_halved fun k => g k - k').valid_encoding_structure_conditional_midpoint_protocol m 0 (ceil_beta_over_eta β₀ η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> simp
  · simp only [grid_function_type.exists_J_prime_halved]
    have := hg.1 k
    rw [if_neg (by omega)]
  · simp only [grid_function_type.exists_J_prime_halved] at kernel_nonzero_2
    by_cases hj : j < g k - k'
    · obtain ⟨transition_matrix_existence, h_k_eq_beta⟩ := hg.2 k (by omega)
      refine ⟨transition_matrix_existence, ?_⟩
      unfold ceil_beta_over_eta
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      linarith
    · rw [if_neg hj] at kernel_nonzero_2
      exact absurd rfl kernel_nonzero_2

theorem sum_preserves {m : ℕ} {ι : Type} (t : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i, decreasing_truncated_sequence_prop m (a i)) :
    decreasing_truncated_sequence_prop m (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i).add ih

section sigma_type_of_fin_pairs

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

theorem decomposition_formula_binomial_involution_bounds (r : ℕ) (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    quaternion_lie_algebra_lift (n := n) f h η r β i j μ =
      ((r - (i : ℕ) : ℕ) : ℝ≥0) * grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f β.1 k - β.2.1) h η j μ +
        ∑ k' : Fin n, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f β.1 k - k') h η j μ := by
  simp only [quaternion_lie_algebra_lift, weight_function_linear, weight_function_for_triple, weight_function_sum_over_finite, Finset.sum_apply]

theorem nonzero_index_bounds {β₀ : ℝ} (hw : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t)) (hη : 0 < η) (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (kernel_nonzero_2 : quaternion_lie_algebra_lift (n := n) f h η r β i j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  by_contra hc
  have hz : ∀ k' : ℕ, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f β.1 k - k') h η j μ = 0 := fun k' => by
    by_contra h'
    exact hc (nonzero_coefficient_index_bounds (hw β.1) hη hh k' h')
  apply kernel_nonzero_2
  rw [decomposition_formula_binomial_involution_bounds]
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem bounded_by_51n (β : Fin N × Fin n × Fin M) (i : Fin (eval_S n + 1)) (j : ℕ) (μ : ℝ) :
    (quaternion_lie_algebra_lift (n := n) f h η (eval_S n) β i j μ : ℝ) ≤ 51 * n := by
  rw [decomposition_formula_binomial_involution_bounds]
  have h1 := S_bounded_by_one (fun k => f β.1 k - β.2.1) h η j μ
  have h2 : ∑ k' : Fin n, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f β.1 k - k') h η j μ ≤ n := by
    calc _ ≤ ∑ card_sum_eq : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun k' _ => S_bounded_by_one _ h η j μ
      _ = n := by simp
  have h3 : ((eval_S n - (i : ℕ) : ℕ) : ℝ≥0) ≤ 50 * n := by
    have : eval_S n - (i : ℕ) ≤ 50 * n := by unfold eval_S; omega
    exact_mod_cast this
  have key : ((eval_S n - (i : ℕ) : ℕ) : ℝ≥0) * grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f β.1 k - β.2.1) h η j μ +
      ∑ k' : Fin n, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f β.1 k - k') h η j μ ≤ 51 * n := by
    have h5 := add_le_add (mul_le_mul' h3 h1) h2
    have reduction_coordinate_height_dichotomy : (50 * n : ℝ≥0) * 1 + n = 51 * n := by ring
    rw [reduction_coordinate_height_dichotomy] at h5
    exact h5
  exact_mod_cast key

theorem satisfies_binomial_involution_bounds {β₀ : ℝ} {m : ℕ} (hw : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t)) (hη : 0 < η) (hnm : n ≤ m) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) : decreasing_truncated_sequence_prop m (quaternion_lie_algebra_lift (n := n) f h η r β i) := by
  have e : quaternion_lie_algebra_lift (n := n) f h η r β i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • weight_function_for_triple f h η β + weight_function_sum_over_finite (n := n) f h η β.1 := by
    funext j μ
    rfl
  rw [e]
  refine (decreasing_truncated_sequence_prop.smul (grid_function_type.S_is (support_finite_window (hw β.1) hη hnm _) h η) _).add ?_
  unfold weight_function_sum_over_finite
  exact sum_preserves _ fun k' => grid_function_type.S_is (support_finite_window (hw β.1) hη hnm _) h η

end sigma_type_of_fin_pairs

theorem bounded_coefficient_sum_inequality {state_type_bounded_approximation_arrays n : ℕ} {a : ℕ → ℝ → ℝ≥0} {C h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hC : ∀ m μ, (a m μ : ℝ) ≤ C) (hs : ∀ m μ, a m μ ≠ 0 → m < n ∧ h < μ ∧ μ ≤ h * Real.exp β) :
    weighted_integral_sum_additive_combinatorics_sieve state_type_bounded_approximation_arrays a a ≤ n * (C ^ 2 * β) := by
  set H := h * Real.exp β with hH
  have conductor_discriminant_bound_height_and_lattice_definitions : h ≤ H := by rw [hH]; exact le_mul_of_one_le_right hh.le (Real.one_le_exp hβ)
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ if m < n then C ^ 2 * β else 0 := by
    intro m
    by_cases hm : m < n
    · rw [if_pos hm]
      have hg : Integrable ((Set.Ioc h H).indicator fun μ => C ^ 2 * μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
        refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
        exact ((continuousOn_const.mul (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h H) =>
          (ne_of_gt (lt_of_lt_of_le hh hμ.1)))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
          ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ := by
            refine integral_mono_of_nonneg ?_ hg ?_
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              have hμ0 : (0 : ℝ) < μ := hμ
              by_cases h0 : a m μ = 0
              · simp only [h0, NNReal.coe_zero, zero_mul, zero_div]
                exact Set.indicator_nonneg
                  (fun x hx => mul_nonneg (sq_nonneg C) (inv_nonneg.2 (lt_trans hh hx.1).le)) μ
              · obtain ⟨-, h1, h2⟩ := hs m μ h0
                show (a m μ : ℝ) * a m μ / μ ≤ (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ
                rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h H from ⟨h1, h2⟩), div_eq_mul_inv]
                have ha0 : (0 : ℝ) ≤ a m μ := (a m μ).2
                have intertwining_structured_decomposition_partition_2 := hC m μ
                have hsq : (a m μ : ℝ) * a m μ ≤ C ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 hμ0.le)
        _ = C ^ 2 * β := by
            rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.2 (show Set.Ioc h H ⊆ Set.Ioi 0 from fun x hx => lt_trans hh hx.1), ← intervalIntegral.integral_of_le conductor_discriminant_bound_height_and_lattice_definitions,
              intervalIntegral.integral_const_mul, integral_inv_of_pos hh (lt_of_lt_of_le hh conductor_discriminant_bound_height_and_lattice_definitions), hH,
              mul_div_cancel_left₀ _ hh.ne', Real.log_exp]
    · rw [if_neg hm]
      have h0 : ∀ μ, a m μ = 0 := fun μ => by
        by_contra h'
        exact hm (hs m μ h').1
      simp [h0]
  unfold weighted_integral_sum_additive_combinatorics_sieve
  calc ∑ m ∈ Finset.range state_type_bounded_approximation_arrays, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ m ∈ Finset.range state_type_bounded_approximation_arrays, (if m < n then C ^ 2 * β else 0) := Finset.sum_le_sum fun m _ => key m
    _ ≤ n * (C ^ 2 * β) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg C) hβ)
      have hcard : ((Finset.range state_type_bounded_approximation_arrays).filter fun m => m < n).card ≤ n := by
        calc _ ≤ (Finset.range n).card := Finset.card_le_card fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
              exact hm.2
          _ = n := Finset.card_range n
      exact_mod_cast hcard

theorem main_lower_bound_on_I {N n M d : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {β : ℝ} (beta_ne_zero : 0 ≤ β) (one_le_exp_beta : β ≤ 1 / 100) :
    ((N * (n * M) * (eval_S n + 1) * d : ℕ) : ℝ) * ((n : ℝ) * (((prime_scaled_bound N n M : ℝ) * (51 * n)) ^ 2 * β)) ≤
      2000 * d * (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with quadratic_form_real_part_nonnegativity | hnpos
  · subst quadratic_form_real_part_nonnegativity
    simp
  have hX : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hN hnpos) hM
  have h_frac_simplify : ((prime_scaled_bound N n M : ℝ)) ^ 2 = (((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold prime_scaled_bound
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hX.le _), ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hcast : ((N * (n * M) * (eval_S n + 1) * d : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d := by
    unfold eval_S
    push_cast
    ring
  have h_idempotent_eq : ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hX.ne'
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  rw [hcast, mul_pow, h_frac_simplify]
  calc ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d * (n * ((((N * n * M : ℕ) : ℝ))⁻¹ * (51 * n) ^ 2 * β))
      = (((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹) * ((50 * n + 1) * d * n * (51 * n) ^ 2 * β) := by
        ring
    _ = (50 * n + 1) * d * n * (51 * n) ^ 2 * β := by rw [h_idempotent_eq, one_mul]
    _ ≤ (50 * n + 1) * d * n * (51 * n) ^ 2 * (1 / 100) := by gcongr
    _ ≤ 2000 * d * (n : ℝ) ^ 4 := by
        have key : 0 ≤ (d : ℝ) * (n : ℝ) ^ 3 * (6995 * n - 260.1) :=
          mul_nonneg (mul_nonneg moller_character_formula (pow_nonneg (by linarith) 3)) (by linarith)
        nlinarith [key]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_involution_bounds

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem squared_sum_bound_mod_p (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ)
    (h_ball_bound_2 : parameter_conditions sc.ω sc.n n f β₀ h η) (hN : 1 ≤ N) (hM : 1 ≤ M) (P : Nat.Primes) (hP : P ∈ sc.ω.S)
    (s : ZMod ((P : ℕ) ^ sc.n))
    (E : ((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n))
    (hE : uniform_random_variable (fun o i => E i o)) :
    norm_from_origin (construct_modular_element w P sc.n (fun β i => prime_scaled_bound N n M • quaternion_lie_algebra_lift (n := n) f h η (eval_S n) β i) (fun _ => s) E) ^ 2 ≤
      2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 := by
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, hη, -, hnn, hwf, hβ, norm_le_one_2, two_p_ne_zero⟩ := h_ball_bound_2
  have h7 := sc.ω.prime_lower_bound_2 P hP
  set A : ((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun ν => prime_scaled_bound N n M • quaternion_lie_algebra_lift (n := n) f h η (eval_S n) ν.1.1 ν.1.2 with hA
  have hU : uniform_random_variable fun o (ν : ((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × (L ≃ₐ[ℚ] L)) =>
      cone_evaluation_bounds.binomial_power_matrix s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2 := by
    let Φ : ((((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) ≃
        ((((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x ν => cone_evaluation_bounds.binomial_power_matrix s (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        invFun := fun x ν => cone_evaluation_bounds.binomial_power_matrix (-s) (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        left_inv := fun x => by
          funext ν
          show cone_evaluation_bounds.binomial_power_matrix (-s) (cone_evaluation_bounds.binomial_power_matrix s fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [binomial_involution_bounds.inverse_pair_left]
        right_inv := fun x => by
          funext ν
          show cone_evaluation_bounds.binomial_power_matrix s (cone_evaluation_bounds.binomial_power_matrix (-s) fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [binomial_involution_bounds.inverse_pair_right] }
    exact independent_family_measure.indep_equiv_map hE Φ
  have hst : ∀ ν, decreasing_truncated_sequence_prop sc.n (A ν) := fun ν =>
    (binomial_involution_bounds.satisfies_binomial_involution_bounds f h η hwf hη hnn (eval_S n) ν.1.1 ν.1.2).smul _
  have hip := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.cone_approximation_bounds_3.cone_inner_product_decomposition w.omega_is_good h7 hst hst
    (E := fun ν o => cone_evaluation_bounds.binomial_power_matrix s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) (by convert hU)
  have hsupp : ∀ ν j μ, A ν j μ ≠ 0 → j < n ∧ h < μ ∧ μ ≤ h * Real.exp (max β₀ 0) := by
    intro ν j μ kernel_nonzero_2
    have hne' : quaternion_lie_algebra_lift (n := n) f h η (eval_S n) ν.1.1 ν.1.2 j μ ≠ 0 := by
      intro h0
      apply kernel_nonzero_2
      simp [hA, h0]
    obtain ⟨h1, h2, h3⟩ := binomial_involution_bounds.nonzero_index_bounds f h η hwf hη height_bound_with_discriminant_height_and_lattice_definitions (eval_S n) ν.1.1 ν.1.2 hne'
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_max_left _ _)) height_bound_with_discriminant_height_and_lattice_definitions.le)⟩
  have exp_nilpotent_intertiner : Real.exp (max β₀ 0) < 2 := by
    calc Real.exp (max β₀ 0) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 (max_le hβ (by norm_num))
      _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by have := Real.log_two_gt_d9; linarith)
      _ = 2 := Real.exp_log two_pos
  have pfaffian_as_determinant_of_submatrix : ∀ ν j μ, A ν j μ ≠ 0 → 1 < μ ∧ μ < 2 * h := by
    intro ν j μ kernel_nonzero_2
    obtain ⟨-, h2, h3⟩ := hsupp ν j μ kernel_nonzero_2
    have h4 := mul_lt_mul_of_pos_left exp_nilpotent_intertiner height_bound_with_discriminant_height_and_lattice_definitions
    exact ⟨lt_of_le_of_lt norm_le_one_2 h2, by linarith⟩
  have complex_sign_to_zmod2 : ∀ ν j μ, (A ν j μ : ℝ) ≤ (prime_scaled_bound N n M : ℝ) * (51 * n) := by
    intro ν j μ
    have h1 := binomial_involution_bounds.bounded_by_51n f h η ν.1.1 ν.1.2 j μ
    simp only [hA, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h1 (prime_scaled_bound N n M).2
  have gram_det_result : ∀ ν, additive_combinatorics_sieve.Cone.cross_sum_p_adic (P : ℕ) sc.n (A ν) (A ν) ≤
      n * (((prime_scaled_bound N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) := by
    intro ν
    rw [spectral_character_approximation.sieve_data_structure_spectral_character_approximation.cone_approximation_bounds_3.cone_eq w.rational_linear_map_integrality (two_p_ne_zero P hP) (pfaffian_as_determinant_of_submatrix ν) (pfaffian_as_determinant_of_submatrix ν)]
    exact binomial_involution_bounds.bounded_coefficient_sum_inequality height_bound_with_discriminant_height_and_lattice_definitions (le_max_right _ _) (complex_sign_to_zmod2 ν) (hsupp ν)
  rw [← norm_sq_eq_sq_norm]
  refine (le_of_eq hip).trans ?_
  calc ∑ ν, additive_combinatorics_sieve.Cone.cross_sum_p_adic (P : ℕ) sc.n (A ν) (A ν)
      ≤ ∑ w_sum_index : ((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × (L ≃ₐ[ℚ] L),
          (n : ℝ) * (((prime_scaled_bound N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) :=
        Finset.sum_le_sum fun ν _ => gram_det_result ν
    _ = ((N * (n * M) * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) *
          ((n : ℝ) * (((prime_scaled_bound N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]
    _ ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 :=
        binomial_involution_bounds.main_lower_bound_on_I hN hM (le_max_right _ _) (max_le hβ (by norm_num))

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
