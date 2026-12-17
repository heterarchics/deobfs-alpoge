module

public import Proofs.error_correction_sieve_bounds
public import Proofs.cyclic_shift_injection
public import Proofs.sieve_cone_construction
import Proofs.binomial_interpolation_bounds
import Proofs.truncated_sequence_weights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000

open Classical in
theorem main_sieve_conclusion_main_sieve_estimates {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {S G : ℝ} (hreg : ultrafilter_growth_data sc.ω S G) (hST : S ≤ sc.T)
    (w_height_gap : sc.e ≤ S⁻¹ ^ 14) (h_tau_le_galois : sc.τ ≤ delta_i S) {N k M r : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (h_ball_bound_2 : parameter_conditions sc.ω sc.n k f β₀ h η)
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (hcard : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) * 26 ≤ S)
    {q : ℕ} [NeZero q] (hq : Real.log q ≤ S) (h_det_norm_lower_bound : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ q)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = ((N * k * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (sc' : sieve_parameter_context) (h_omega_ge_half : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (coroot_commutes_with_other_e : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ delta_i S) {R galois_descent_criterion_number_theoretic_transfer h_analytic_expr : ℝ} (hR : R ≤ S ^ 7) (hε : 0 ≤ h_analytic_expr) (hε₁ : h_analytic_expr ≤ 1) (h_diff_on_aeval : 0 ≤ galois_descent_criterion_number_theoretic_transfer)
    (h_remaining_21 : galois_descent_criterion_number_theoretic_transfer ≤ G)
    (hB : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * galois_descent_criterion_number_theoretic_transfer) + S ^ 30 ≤ G)
    (he : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (h_analytic_expr + 1 / S) ≤ 1)
    (h_final_bound_6 : ∀ J : ∀ α : Fin N × Fin k × Fin M, w.field_sieve_data sc' q (weight_function_for_triple f h η α), w.multi_sieve_quality J R galois_descent_criterion_number_theoretic_transfer h_analytic_expr)
    (kernel_nonzero_2 : Nonempty (∀ α : Fin N × Fin k × Fin M, w.field_sieve_data sc' q (weight_function_for_triple f h η α))) :
    w.compatibility_condition_extension_data_boundedness sc.ω S sc.n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • quaternion_lie_algebra_lift (n := k) f h η r ν.1 ν.2.1) (fun _ => q)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * galois_descent_criterion_number_theoretic_transfer) + S ^ 30)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (h_analytic_expr + 1 / S) + 1 / S) := by
  classical
  have transition_matrix_existence : 0 < k := hk
  have hS1 : (1 : ℝ) ≤ S := by have := hreg.1; linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_entropy_bound_8 : 1 ≤ Fintype.card D := Fintype.card_pos
  have h_product_lower_bound_4 : 1 ≤ N * k * M := Nat.mul_pos (Nat.mul_pos hN hk) hM
  have hX : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) ≤ S := by
    have h0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h_max_bound_4 : ∀ m : ℕ, m ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) → (m : ℝ) ≤ S := by
    intro m hm
    have := (Nat.cast_le (α := ℝ)).mpr hm
    push_cast at this hcard ⊢
    linarith
  have k_le_x_pow_nine : k * (r + 1) ≤ N * k * M * (r + 1) * Fintype.card D := by
    calc k * (r + 1) = 1 * k * 1 * (r + 1) * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
  have h_convolution : (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ≤ S := by
    apply h_max_bound_4
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) = N * k * M * 1 * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr <;> omega
      _ ≤ _ := by omega
  have hσ : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × D) : ℝ) ≤ S := by
    apply h_max_bound_4
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) * ((r + 1) * Fintype.card D) = N * k * M * (r + 1) * Fintype.card D := by ring
      _ ≤ _ := by omega
  have hrk : ((r + k : ℕ) : ℝ) ≤ S := by
    apply h_max_bound_4
    have h2 : 2 ≤ r + 1 := by omega
    have : r + k ≤ 26 * (k * (r + 1)) := by nlinarith
    omega
  have log_height_bound_9 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := by
    intro P hP
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpn : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have house_pow_le_pow_house : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by
      have h4 := h_det_norm_lower_bound P hP
      have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      nlinarith
    have zero_character_bounded_denominator : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := by positivity
    calc (sc.n : ℝ) * Real.log P = Real.log (((P : ℕ) : ℝ) ^ sc.n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log zero_character_bounded_denominator house_pow_le_pow_house
      _ ≤ S := hq
  have h_good_regime : parameter_size_constraints_complexity_degree_bounds sc.ω S sc.n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × D => q) :=
    fun _ => ⟨hq, h_det_norm_lower_bound⟩
  have h_size_constraints_2 : parameter_size_constraints_complexity_degree_bounds sc.ω S sc.n (fun _ : Fin N × Fin k × Fin M => q) := fun _ => ⟨hq, h_det_norm_lower_bound⟩
  have specialized_chart_implication : ∀ (g : ℤ → ℕ) (j : ℕ) (μ : ℝ), grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ ≤ 1 := by
    intro g j μ
    unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
    split_ifs <;> simp
  have h_lin_indep_2 : ∀ (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ), weight_function_for_triple f h η β j μ ≤ 1 :=
    fun β j μ => specialized_chart_implication _ j μ
  have weight_sum_bound : ∀ (t : Fin N) (j : ℕ) (μ : ℝ), weight_function_sum_over_finite (n := k) f h η t j μ ≤ k := by
    intro t j μ
    unfold weight_function_sum_over_finite
    simp only [Finset.sum_apply]
    exact (Finset.sum_le_sum fun c _ => specialized_chart_implication _ j μ).trans (by simp)
  have h_c0_le_one : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h_product_lower_bound_4) (by norm_num)
  have k_subset_s : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ),
      ((c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i) j μ : ℝ) ≤ S := by
    intro β i j μ
    have e : (c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i) j μ =
        c₀ * (((r - (i : ℕ) : ℕ) : ℝ≥0) * weight_function_for_triple f h η β j μ + weight_function_sum_over_finite (n := k) f h η β.1 j μ) := rfl
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) * weight_function_for_triple f h η β j μ + weight_function_sum_over_finite (n := k) f h η β.1 j μ ≤
        ((r + k : ℕ) : ℝ≥0) := by
      have h3 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
      calc _ ≤ (r : ℝ≥0) * 1 + k := add_le_add (mul_le_mul' h3 (h_lin_indep_2 β j μ)) (weight_sum_bound β.1 j μ)
        _ = ((r + k : ℕ) : ℝ≥0) := by push_cast; ring
    rw [e, NNReal.coe_mul]
    have h4 : (((r - (i : ℕ) : ℕ) : ℝ≥0) * weight_function_for_triple f h η β j μ + weight_function_sum_over_finite (n := k) f h η β.1 j μ : ℝ≥0) ≤
        ((r + k : ℕ) : ℝ) := by exact_mod_cast h1
    calc (c₀ : ℝ) * _ ≤ 1 * ((r + k : ℕ) : ℝ) :=
          mul_le_mul h_c0_le_one h4 (NNReal.coe_nonneg _) zero_le_one
      _ ≤ S := by linarith
  have h_bdd_coeff_cond : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S sc.n (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => c₀ • weight_function_for_triple f h η α) := by
    refine ⟨fun P _ => ⟨fun α => binomial_matrix_interpolation_properties.scalar_mult_preserves_condition_scalar_mult_equiv_constructions (binomial_matrix_interpolation_properties.satisfies_property_binomial_matrix_interpolation_properties_2 h_ball_bound_2 α) c₀,
      fun α m μ => ?_⟩, h_convolution, log_height_bound_9⟩
    have e : ((c₀ • weight_function_for_triple f h η α) m μ : ℝ) = c₀ * weight_function_for_triple f h η α m μ := rfl
    have h1 : (weight_function_for_triple f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast h_lin_indep_2 α m μ
    rw [e]
    nlinarith [NNReal.coe_nonneg (weight_function_for_triple f h η α m μ), NNReal.coe_nonneg c₀]
  have h_bounded_coeff_cond : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S sc.n
      (fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • quaternion_lie_algebra_lift (n := k) f h η r ν.1 ν.2.1) :=
    ⟨fun P _ => ⟨fun ν => binomial_matrix_interpolation_properties.scalar_mult_preserves_condition_scalar_mult_equiv_constructions (binomial_matrix_interpolation_properties.interpolation_preserves_property_binomial_matrix_interpolation_properties
      (binomial_matrix_interpolation_properties.satisfies_property_binomial_matrix_interpolation_properties_2 h_ball_bound_2 ν.1) (binomial_matrix_interpolation_properties.satisfies_property_binomial_matrix_interpolation_properties_3 h_ball_bound_2 ν.1.1) ν.2.1) c₀,
      fun ν m μ => k_subset_s ν.1 ν.2.1 m μ⟩, hσ, log_height_bound_9⟩
  obtain ⟨J⟩ := kernel_nonzero_2
  haveI : Nonempty (Fin N × Fin k × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hk⟩, ⟨0, hM⟩)⟩
  have h_deriv_bound_4 : (c₀ : ℝ) = (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hc₀, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      mul_assoc]
  have hst' : bounded_coefficient_condition_additive_combinatorics_sieve sc'.ω S sc'.n
      (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => weight_function_for_triple f h η α) := by
    rw [h_omega_ge_half, hn']
    refine ⟨fun P _ => ⟨fun α => binomial_matrix_interpolation_properties.satisfies_property_binomial_matrix_interpolation_properties_2 h_ball_bound_2 α, fun α m μ => ?_⟩, h_convolution, log_height_bound_9⟩
    have : (weight_function_for_triple f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast h_lin_indep_2 α m μ
    linarith
  have param_size_bound : parameter_size_constraints_complexity_degree_bounds sc'.ω S sc'.n (fun _ : Fin N × Fin k × Fin M => q) := by rw [h_omega_ge_half, hn']; exact h_size_constraints_2
  have h_level_bounds : ultrafilter_growth_data sc'.ω S G := by rw [h_omega_ge_half]; exact hreg
  have Hp := scaling_preserves_property_sieve_cone_convolution_main_constructions (w := w) (sc := sc') h_level_bounds hT' coroot_commutes_with_other_e hτ' param_size_bound hst' J hR h_remaining_21 hε hε₁ (h_final_bound_6 J) h_deriv_bound_4
  rw [h_omega_ge_half, hn'] at Hp
  set s : Finset (Σ _ : Fin (r + 1) × D, ℕ) :=
    Finset.univ.sigma fun x : Fin (r + 1) × D => Finset.range (r - (x.1 : ℕ) + k) with h_s_def
  set emb : (Σ _ : Fin (r + 1) × D, ℕ) → (Fin N × Fin k × Fin M) ↪ (Fin N × Fin k × Fin M) × Fin (r + 1) × D :=
    fun x => ⟨pair_equiv_fin_mul x.1.1 x.1.2 x.2 transition_matrix_existence, cyclic_shift_injection x.1.1 x.1.2 x.2 transition_matrix_existence⟩ with h_next_component
  have hG : ∑ i ∈ Finset.range (r + 1), (r - i) = r * (r + 1) / 2 := by
    have h1 := Finset.sum_range_reflect (fun j => j) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  have card_eq_formula_2 : s.card = Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) := by
    rw [h_s_def, Finset.card_sigma]
    simp only [Finset.card_range]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r - i + k) (r + 1), Finset.sum_add_distrib, hG]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsN : s.card ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
    rw [card_eq_formula_2]
    have h1 : r * (r + 1) / 2 ≤ 25 * k * (r + 1) :=
      Nat.div_le_of_le_mul (by rw [hr]; nlinarith)
    have h2 : r * (r + 1) / 2 + (r + 1) * k ≤ 26 * (k * (r + 1)) := by nlinarith
    calc Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) ≤ Fintype.card D * (26 * (k * (r + 1))) :=
          Nat.mul_le_mul_left _ h2
      _ = 26 * (k * (r + 1) * Fintype.card D) := by ring
      _ ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
          have h3 : k * (r + 1) * Fintype.card D ≤ N * k * M * (r + 1) * Fintype.card D := by
            calc k * (r + 1) * Fintype.card D = 1 * k * 1 * (r + 1) * Fintype.card D := by ring
              _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
          omega
  have hs : (s.card : ℝ) ≤ S := h_max_bound_4 _ hsN
  have hcs : (s.card : ℝ) = ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by rw [card_eq_formula_2]
  have hc1 : (1 : ℝ) ≤ ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by
    have : 0 < (r + 1) * k := Nat.mul_pos (Nat.succ_pos r) hk
    exact_mod_cast Nat.mul_pos h_entropy_bound_8 (Nat.lt_of_lt_of_le this (Nat.le_add_left _ _))
  have hBs : (s.card : ℝ) * (c₀ * galois_descent_criterion_number_theoretic_transfer) ≤ G := by
    rw [hcs]; linarith [pow_nonneg hS0 30]
  have hS' : (0 : ℝ) ≤ 1 / S := by positivity
  have bilinear_form_action_on_e_j : h_analytic_expr + 1 / S ≤ 1 := by
    have h0 : (0 : ℝ) ≤ h_analytic_expr + 1 / S := by linarith
    have := mul_le_mul_of_nonneg_right hc1 h0
    linarith
  have key : (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • weight_function_for_triple f h η α) 0) =
      fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • quaternion_lie_algebra_lift (n := k) f h η r ν.1 ν.2.1 := by
    funext P ν
    have hx : ∀ (y : Fin (r + 1) × D) (c : ℕ),
        Function.extend (pair_equiv_fin_mul y.1 y.2 c transition_matrix_existence) (fun α => c₀ • weight_function_for_triple f h η α) 0 ν =
          c₀ • Function.extend (pair_equiv_fin_mul y.1 y.2 c transition_matrix_existence) (weight_function_for_triple f h η) 0 ν := by
      intro y c
      simp only [Function.extend_def]
      split_ifs <;> simp
    rw [Finset.sum_apply, h_s_def, Finset.sum_sigma]
    simp only [h_next_component, Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => hx y c]
    have hy : ∀ y : Fin (r + 1) × D, ∑ c ∈ Finset.range (r - (y.1 : ℕ) + k),
        c₀ • Function.extend (pair_equiv_fin_mul y.1 y.2 c transition_matrix_existence) (weight_function_for_triple f h η) 0 ν =
          c₀ • (if ν.2 = (y.1, y.2) then quaternion_lie_algebra_lift (n := k) f h η r ν.1 y.1 else 0) := by
      intro y
      rw [← Finset.smul_sum, sum_extend_by_default]
    rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.smul_sum]
    congr 1
    simp only [Prod.mk.eta]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hsum : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • weight_function_for_triple f h η α) 0) :=
    by rw [key]; exact h_bounded_coeff_cond
  have lattice_reindexing_linear_maps : w.compatibility_condition_extension_data_boundedness sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • weight_function_for_triple f h η α) 0)
      (fun _ => q) (s.card * (c₀ * galois_descent_criterion_number_theoretic_transfer) + S ^ 30) (s.card * (h_analytic_expr + 1 / S) + 1 / S) :=
    spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.compatibility_condition_extension_data_boundedness.step_sub_sup (q₀ := fun _ => q) (q := fun _ => q) hreg s hs emb (fun _ _ _ => rfl) h_good_regime h_bdd_coeff_cond
      hsum hBs bilinear_form_action_on_e_j Hp
  rw [← hcs]
  rw [key] at lattice_reindexing_linear_maps
  exact lattice_reindexing_linear_maps

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates
