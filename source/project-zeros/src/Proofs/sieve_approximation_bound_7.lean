module
public import Proofs.galois_separation_bounds
public import Proofs.matroid_field_bridge
import Proofs.mellin_cone_bounds
import Proofs.field_galois_approx
import Proofs.projection_contraction_props
import Proofs.reduction_modulo_prime_power
import Proofs.covering_contraction
import Proofs.rat_integral_functional
import Proofs.weighted_prime_exception_bound
import Proofs.zeta_frobenius_convergence
import Proofs.lift_construction_height_bound
import Proofs.projection_orth_decomp
import Proofs.shifted_step_subobject
public import Proofs.field_galois_approximation

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem main_approximation_bound_field_galois_approximation_3 (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation h_lo_nonneg τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, decreasing_truncated_sequence_prop n (b i)) (const_coeff_one : 1 ≤ homogeneous_approximation)
    (b_le_approximation : ∀ i m μ, (b i m μ : ℝ) ≤ homogeneous_approximation) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≤ b (none, approximation_step_frobenius_approximation_convergence) m μ ∧
      b (none, approximation_step_frobenius_approximation_convergence) (m + 1) μ ≤ b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ) {k : ℕ} (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≠ 0 → μ ≤ homogeneous_approximation ∧
      2 * μ / k ≤ (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ∧
      (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ approximation_step_frobenius_approximation_convergence → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.tendsto_to_zero_transverse_tendsto ω) (supported_by_k_3 : w.supported_by_K_only ≤ T)
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n), w.evasion_condition_field_sieve_construction_2 P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective (fun v => (cN v : ZMod P)))
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k) (hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.finite_step_range_condition (D.z v)) (hD : ∀ v, w.rat_integral_def (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n τ E V → dist (w.residual_map P (D.z v)) (w.omega_is_good.cone_module_from_family P n b
        (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {radius_x : ℝ} {x : w.W.M.F} (hx₀ : x.step_mean = 0) (hxA : w.approximation_sequence x R B e)
    (hx : ω.weight_exception_sum_bound radius_x fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n τ E' V →
      dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P n (b ∘ Equiv.swap (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence)) E') ≤ e)
    (hε : radius_x + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (h_scaling_factor : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair (1, 0)).is_rat_of) x ≤ 3 * (e₁ + e) + 2 * homogeneous_approximation * T / k + 10 := by
  classical
  have h_plift_bound : PLift ((((k : ℝ) + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) := ⟨hΛ⟩
  clear hΛ
  have transition_matrix_existence : 0 < k := by omega
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast transition_matrix_existence
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.functional_nonneg (hfin ⟨0, transition_matrix_existence⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have r_nonneg : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, transition_matrix_existence⟩)
  have valuation_subring_integral : 0 ≤ T := by linarith only [hT]
  have card_bound_15 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    rw [Fintype.card_option]; push_cast; linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (σ₀ ⊕ σ₁))]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have card_dependent_le_n : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hcard, card_bound_15, hD1]
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := hD1.trans w.card_D_le_bound
  have h_antidiag_card_bound : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hG : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
      rw [w.card_D_eq_finrank]
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod]
    push_cast
    rw [hG]
    linarith only [hcard]
  set parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => upper_unipotent_matrix_field_valuation_galois (((cN v : ℤ)) : 𝓞 L) with h_cond
  set auxiliary_structure_analytic_functions_and_graded_rings : ℕ := Finset.univ.sup D.R with h_integrally_closed
  have d_r_le_aux : ∀ v, D.R v ≤ auxiliary_structure_analytic_functions_and_graded_rings := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => (((cN v : ℤ) : L) : OnePoint L) with hnd
  have h_nd_injective_2 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set int_matrix_to_rat_bilinear_form_shift_operator : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_shift_operator_def
  have h_witness_70 : ∀ v, int_matrix_to_rat_bilinear_form_shift_operator (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_shift_operator_def, dif_pos hex]
    rw [h_nd_injective_2 hex.choose_spec]
  have det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1 := by
    intro v
    simp [h_cond, upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0 := by
    intro v v' h_mul_self_sqrt
    simp only [h_cond]
    rw [matrix_determinant_difference]
    intro h
    apply h_mul_self_sqrt
    apply hc
    have h' : ((cN v - cN v' : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by simpa using h
    have := Int.cast_injective h'
    omega
  set Hn : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with term_odirzr
  have hn_ge_one : 1 ≤ Hn := by omega
  have coeff_bound_2 : ∀ v, |((cN v : ℤ) : ℝ)| + 1 ≤ Hn := by
    intro v
    have hle : (cN v).natAbs ≤ Finset.univ.sup (fun v => (cN v).natAbs) :=
      Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)
    rw [term_odirzr]
    push_cast
    rw [← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
    have : ((cN v).natAbs : ℝ) ≤ (Finset.univ.sup (fun v => (cN v).natAbs) : ℕ) := by exact_mod_cast hle
    linarith
  have hH : ∀ v i i', NumberField.house ((parameterized_level_map v i i' : 𝓞 L) : L) ≤ Hn := fun v i i' =>
    (house_bound_rational_integer (cN v) i i').trans (coeff_bound_2 v)
  have one_le_hn : (1 : ℝ) ≤ Hn := by exact_mod_cast hn_ge_one
  have hp₁ : NumberField.house (((1 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact one_le_hn
  have hp₂ : NumberField.house (((0 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hoff : ∀ v, parameterized_level_map v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + parameterized_level_map v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2 ≠ 0 := by
    intro v
    simp [h_cond, upper_unipotent_matrix_field_valuation_galois]
  have h_form_vanishes : ∀ v, linear_form_apply_field_galois_approximation (algebraMap (𝓞 L) L) (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0 := by
    intro v
    simp [linear_form_apply_field_galois_approximation, h_cond, upper_unipotent_matrix_field_valuation_galois, hnd, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
  have h_finite_step_range : ∀ v, w.finite_step_range_condition (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) := fun v => by rw [h_witness_70]; exact hfin v
  have circle_integrable : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) auxiliary_structure_analytic_functions_and_graded_rings := fun v => by rw [h_witness_70]; exact (D.int v).mono (d_r_le_aux v)
  obtain ⟨hFf, h_extra_hypothesis_4, h_measurable_5, energy_minus_max_def, h_approx_sieve, h_sieve_bound_7, approximation_last_component⟩ := main_approximation_and_sieve_bound w parameterized_level_map det_bound_divisibility hap hn_ge_one hH (p := (1, 0))
    isCoprime_one_left hp₁ hp₂ hoff nd h_form_vanishes int_matrix_to_rat_bilinear_form_shift_operator h_finite_step_range circle_integrable OnePoint.infty (by simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3])
  have h_finite_dim := height_upper_bound_integer w parameterized_level_map det_bound_divisibility hap hn_ge_one hH (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left
    (by simpa using hoff) nd h_form_vanishes int_matrix_to_rat_bilinear_form_shift_operator h_finite_step_range circle_integrable OnePoint.infty (by simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3])
  set F := scaled_approximation nd int_matrix_to_rat_bilinear_form_shift_operator auxiliary_structure_analytic_functions_and_graded_rings OnePoint.infty with h_theta_zero_linear
  have support_pair_eq : D.mk_step_function_data.support_pair (1, 0) = F := by
    rw [h_theta_zero_linear]
    unfold scaled_approximation
    rw [weighted_sum_via_enumeration D (Finset.univ.image nd) int_matrix_to_rat_bilinear_form_shift_operator auxiliary_structure_analytic_functions_and_graded_rings nd (by simp)
      (fun v => by rw [diag_action_eq_linear_form D (algebraMap (𝓞 L) L) (parameterized_level_map := parameterized_level_map) (fun v => hg v) v]; exact h_form_vanishes v)
      (fun v => (h_witness_70 v).symm) d_r_le_aux]
    rfl
  rw [support_pair_eq]
  have aux_le_r : (auxiliary_structure_analytic_functions_and_graded_rings : ℝ) ≤ R := by
    obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, transition_matrix_existence⟩, Finset.mem_univ _⟩ D.R
    have e : (auxiliary_structure_analytic_functions_and_graded_rings : ℝ) = D.R v := by rw [h_integrally_closed, boolean_component_weight]
    rw [e]
    exact hR v
  have h_log_bound_133 : Real.log Hn ≤ T := by
    obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, transition_matrix_existence⟩, Finset.mem_univ _⟩ (fun v => (cN v).natAbs)
    have e : (Hn : ℝ) = 1 + |(cN v : ℝ)| := by
      rw [term_odirzr, boolean_component_weight]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact nonvanishing_log_representation v
  set type_e : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with pure_shimura_hypothesis
  have h_lambda_nonneg_2 : PLift (type_e ^ 10 ≤ ω.Λ) := h_plift_bound
  have r_pow_nonneg : (0 : ℝ) ≤ auxiliary_structure_analytic_functions_and_graded_rings := Nat.cast_nonneg _
  obtain ⟨h_composite_bound, h_linear_map_2, hBS, bound_lower, mul_bound⟩ : 300 ≤ type_e ∧ (k : ℝ) + T + R + B + 1 ≤ type_e ∧ (k : ℝ) * B ≤ type_e ∧
      (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings ≤ type_e ∧ 2 * R + 1 ≤ type_e := parameter_domination_bounds (by exact_mod_cast hk) r_nonneg hB0 hT aux_le_r
  clear_value type_e
  clear pure_shimura_hypothesis
  have h_u_pos : 0 < type_e := lt_of_lt_of_le (by norm_num) h_composite_bound
  have hS1 : (1 : ℝ) ≤ type_e := by linarith only [h_composite_bound]
  have hTS : T ≤ type_e := by linarith only [h_linear_map_2, from_membership, r_nonneg, hB0]
  have h_support_bound_5 : w.supported_by_K_only ≤ type_e := supported_by_k_3.trans hTS
  have h_card_le_bound_2 : (Fintype.card w.D : ℝ) ≤ type_e := card_dependent_le_n.trans hTS
  have h_sum_eq_9 : ∑ v, w.rat_integral_def (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) ≤ k * B := by
    calc ∑ v, w.rat_integral_def (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_witness_70]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_h_pos : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos one_le_hn
  obtain ⟨hL, hL2⟩ := log_product_bound_field_galois_approximation_2 h_h_pos h_k_le_d h_u_pos h_log_bound_133 aux_le_r h_linear_map_2 hB0 bound_lower from_membership r_nonneg
  have h_approx_bound_24 : ht ((1, 0) : ℤ × ℤ) = 0 := by simp [ht]
  have hsq : ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 ≤ type_e ^ 2 := pow_le_pow_left₀ (mul_nonneg h_k_le_d.le r_pow_nonneg) bound_lower 2
  have det_diophantine : type_e ≤ type_e ^ 4 := le_self_pow₀ hS1 (by norm_num)
  have hDF : w.rat_integral_def F ≤ 4 * type_e ^ 4 := by
    have h1 : w.supported_by_K_only * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings + 1)) + ht ((1, 0) : ℤ × ℤ)) ≤
        type_e * type_e ^ 2 * (2 * type_e) := by
      rw [h_approx_bound_24, add_zero]
      have h_log_nonneg_59 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings + 1)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [one_le_hn])
          (by linarith only [mul_nonneg h_k_le_d.le r_pow_nonneg]))
      have ha : w.supported_by_K_only * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 ≤ type_e * type_e ^ 2 :=
        mul_le_mul h_support_bound_5 hsq (sq_nonneg _) h_u_pos.le
      exact mul_le_mul ha hL2 h_log_nonneg_59 (by positivity)
    have e : type_e * type_e ^ 2 * (2 * type_e) = 2 * type_e ^ 4 := by ring
    have h4 : 0 ≤ type_e ^ 4 := by positivity
    have hF' := h_finite_dim
    linarith only [hF', h_sum_eq_9, hBS, h1, e, det_diophantine, h4]
  have threshold_bound_2 : top_val (w.W.M.Sub Unit) = 1 := by
    rw [finite_strict_complete_distance.val_eq_M_val]
    exact w.W.mass
  have step_mean_bound_2 : |F.step_mean| ≤ k * auxiliary_structure_analytic_functions_and_graded_rings := (h_extra_hypothesis_4.ball_bounds threshold_bound_2).2
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_step_result_3 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_mem_ring : w.IsRat (κ • F.is_rat_of) (2 * auxiliary_structure_analytic_functions_and_graded_rings) (4 * type_e ^ 4) := by
    have h := (Ext.IsRat.is_rat_of hFf h_extra_hypothesis_4).smul κ
    refine h.mono ?_ ?_
    · rw [h_step_result_3, inv_mul_le_iff₀ h_k_le_d]
      linarith only [step_mean_bound_2]
    · rw [h_step_result_3]
      have h_d_ne_zero_3 : 0 ≤ w.rat_integral_def F := w.functional_nonneg hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ from_membership) h_d_ne_zero_3
      linarith only [this, hDF]
  have h_is_integral_10 : w.approximation_sequence (κ • F.is_rat_of) (2 * auxiliary_structure_analytic_functions_and_graded_rings) (4 * type_e ^ 4) 0 := ⟨_, h_mem_ring, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * type_e) with hK
  have abs_norm_pos_3 : 0 < K := by positivity
  have h_kernel_nonzero_7 := w.counting_bound_main hω energy_minus_max_def h_approx_sieve h_sieve_bound_7 abs_norm_pos_3
  have main_conjunction_third_group_holds : ω.weight_exception_sum_bound (1 / 8) fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative, energy_minus_max_def (w.prime_index_pair P hP) < K := by
    refine prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) h_kernel_nonzero_7 ?_ (fun P _ h => h)
    refine ratio_bound_eighth h_composite_bound h_lambda_nonneg_2.down ?_
    have hs0 : 0 ≤ ∑ v, w.rat_integral_def (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) := Finset.sum_nonneg fun v _ => w.functional_nonneg (h_finite_step_range v)
    have h_last_bound_3 : 0 ≤ w.supported_by_K_only * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 * Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings) := by
      rcases Nat.eq_zero_or_pos auxiliary_structure_analytic_functions_and_graded_rings with h0 | hpos
      · rw [h0]; simp
      · have h_one_le_aux : (1 : ℝ) ≤ auxiliary_structure_analytic_functions_and_graded_rings := by exact_mod_cast hpos
        refine mul_nonneg (mul_nonneg (by       linarith only [h_supported_by_k_2]) (sq_nonneg _)) (Real.log_nonneg ?_)
        exact one_le_mul_of_one_le_of_one_le    (one_le_mul_of_one_le_of_one_le
          (by linarith only [one_le_hn]) from_membership) h_one_le_aux
    have hX : 2 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * (∑ v, w.rat_integral_def (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) + w.supported_by_K_only * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 *
        Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings)) ≤ 2 * type_e * (type_e + type_e ^ 4) :=
      polynomial_bound_two_S h_support_bound_5 hsq h_u_pos h_supported_by_k_2 hL h_sum_eq_9 hBS bound_lower hs0 h_last_bound_3
    have h_pow_le_pow_18 : type_e ^ 3 ≤ type_e ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_log_height_nonneg_4 : 0 ≤ 2 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * (∑ v, w.rat_integral_def (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) + w.supported_by_K_only * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 *
        Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings)) := by
      have := h_sieve_bound_7 ∅
      rw [Finset.sum_empty] at this
      exact this
    calc (Fintype.card w.D : ℝ) * (2 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * (∑ v, w.rat_integral_def (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) + w.supported_by_K_only * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 *
          Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings))) ≤ type_e * (2 * type_e * (type_e + type_e ^ 4)) :=
          mul_le_mul h_card_le_bound_2 hX h_log_height_nonneg_4 h_u_pos.le
      _ = 2 * type_e ^ 3 + 2 * type_e ^ 6 := by ring
      _ ≤ 20000 * type_e ^ 6 := by linarith only [h_pow_le_pow_18, pow_nonneg h_u_pos.le 6]
  have weight_finset_sum := prime_weight_structure.weight_condition_finset_sum (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n), w.evasion_condition_field_sieve_construction_2 P n τ E V →
      dist (w.residual_map P (D.z v)) (w.omega_is_good.cone_module_from_family P n b
        (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => almost_every v)
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := ω) (prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := ω) (prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := ω) hx weight_finset_sum) injective_mod_p) main_conjunction_third_group_holds
  have h_main_bound_3 : ω.weight_exception_sum_bound (radius_x + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.residual_map P x) (w.residual_map P (κ • F.is_rat_of)) ≤ e₁ + e + 2 * homogeneous_approximation * T / k + 1 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) cubic_diophantine_bound_for_helper_fn le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_membership⟩, next_witness⟩, mul_le_mul_right_3⟩
    have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hω hP
    have h7 := ω.prime_lower_bound_2 P hP
    obtain ⟨E, hE⟩ := evasion_condition P hP
    have h_support_exists : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun i m μ h =>
      ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (prime_lower_bound P hP)⟩
    have h_dist_bound_22 : ∀ v, dist (w.residual_map P (D.z v)) (w.omega_is_good.cone_module_from_family P n b
        (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
      fun v => h_membership v (Finset.mem_univ v) E hE
    have h_valuation_lt_one_3 : dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P n (b ∘ Equiv.swap (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence)) E) ≤ e :=
      hxP E hE
    have trunc_error_bound : uniform_random_variable fun o i => E i o := by convert hE.1
    have hpr := mellin_transform_and_cone_invariance.dist_bound_under_swap_and_scaling w P h_weighted_homog_sum h7 hT (hn P hP) j approximation_step_frobenius_approximation_convergence h_antidiag_card_bound b hb const_coeff_one b_le_approximation
      h_support_exists hint hk sieve_nonzero_cond E trunc_error_bound cN next_witness D.z h_dist_bound_22 x h_valuation_lt_one_3
    have int_cast_preserved : ∀ a : ℤ, w.ι P h_weighted_homog_sum (a : 𝓞 L) = (a : algebraic_closure_zmod P) := fun a => map_intCast _ a
    have h_injective_6 : Function.Injective fun v => ((cN v : ℤ) : algebraic_closure_zmod P) := by
      intro a a' h
      apply next_witness
      apply (algebraMap (ZMod P) (algebraic_closure_zmod P)).injective
      simpa [map_intCast] using h
    set bilinear_form_nondegenerate_on_S : Fin k → OnePoint (algebraic_closure_zmod P) := fun v => (((cN v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) with h_not_diff
    have bilinear_injective : Function.Injective bilinear_form_nondegenerate_on_S := fun a a' h => h_injective_6 (OnePoint.coe_injective h)
    set z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, (((cN v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = s then w.residual_map P (D.z h.choose) else 0
      with hz_def
    have h_z_transfer : ∀ v, z' (bilinear_form_nondegenerate_on_S v) = w.residual_map P (D.z v) := by
      intro v
      have hex : ∃ v', (((cN v' : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = bilinear_form_nondegenerate_on_S v := ⟨v, rfl⟩
      simp only [hz_def, dif_pos hex]
      rw [bilinear_injective hex.choose_spec]
    have hz' : ∀ v, z' (bilinear_form_nondegenerate_on_S v) = w.field_map (w.prime_index_pair P h_weighted_homog_sum) (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) := by
      intro v
      rw [h_z_transfer, h_witness_70, w.prime_indexed_map_coincides h_weighted_homog_sum]
    have h_q_plus_one_bound : Pairwise fun v v' => (w.prime_index_pair P h_weighted_homog_sum).1.ι (parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0) ≠ 0 := by
      intro v v' h_mul_self_sqrt
      show w.ι P h_weighted_homog_sum (parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0) ≠ 0
      simp only [h_cond]
      rw [matrix_determinant_difference, int_cast_preserved]
      intro h
      apply h_mul_self_sqrt
      apply h_injective_6
      have h2 : ((cN v : ℤ) : algebraic_closure_zmod P) - ((cN v' : ℤ) : algebraic_closure_zmod P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h2
    have card_lower_bound_5 : ∀ v, (w.prime_index_pair P h_weighted_homog_sum).1.ι (parameterized_level_map v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 +
        parameterized_level_map v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0 := by
      intro v
      show w.ι P h_weighted_homog_sum (parameterized_level_map v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + parameterized_level_map v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0
      simp [h_cond, upper_unipotent_matrix_field_valuation_galois]
    have h_lfa_vanishes : ∀ v, linear_form_apply_field_galois_approximation (w.prime_index_pair P h_weighted_homog_sum).1.ι (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (bilinear_form_nondegenerate_on_S v)) = 0 := by
      intro v
      have e0 : parameterized_level_map v 0 0 = 1 := by simp [h_cond, upper_unipotent_matrix_field_valuation_galois]
      have e1 : parameterized_level_map v 0 1 = -((cN v : ℤ) : 𝓞 L) := by simp [h_cond, upper_unipotent_matrix_field_valuation_galois]
      show w.ι P h_weighted_homog_sum (parameterized_level_map v 0 0) * ((cN v : ℤ) : algebraic_closure_zmod P) + w.ι P h_weighted_homog_sum (parameterized_level_map v 0 1) * 1 = 0
      rw [e0, e1, map_one, map_neg, int_cast_preserved]
      ring
    have h_period_bound : dist (w.field_map (w.prime_index_pair P h_weighted_homog_sum) F) (scaled_approximation bilinear_form_nondegenerate_on_S z' auxiliary_structure_analytic_functions_and_graded_rings OnePoint.infty) ^ 2 ≤
        4 * k * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def (w.prime_index_pair P h_weighted_homog_sum) :=
      approximation_last_component (w.prime_index_pair P h_weighted_homog_sum) h_q_plus_one_bound card_lower_bound_5 bilinear_form_nondegenerate_on_S h_lfa_vanishes z' hz' OnePoint.infty
        (by show (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (OnePoint.infty : OnePoint (algebraic_closure_zmod P))).1 * w.ι P h_weighted_homog_sum 0 =
          (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (OnePoint.infty : OnePoint (algebraic_closure_zmod P))).2 * w.ι P h_weighted_homog_sum 1; simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3])
    have hint' : ∀ s ∈ Finset.univ.image bilinear_form_nondegenerate_on_S, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z' s) auxiliary_structure_analytic_functions_and_graded_rings := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [h_z_transfer]
      exact w.projection_preserves_integrality h_weighted_homog_sum ((D.int v).mono (d_r_le_aux v))
    have hfz : scaled_approximation bilinear_form_nondegenerate_on_S z' auxiliary_structure_analytic_functions_and_graded_rings OnePoint.infty = limit_of_frobenius_twists (P : ℕ) (Finset.univ.image bilinear_form_nondegenerate_on_S) z' OnePoint.infty := by
      unfold scaled_approximation
      rw [← zeta_equals_partial_zeta_bounded (P : ℕ) _ z' _ hint']
    have moller_column_decomposition : dist (w.residual_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image bilinear_form_nondegenerate_on_S) z' OnePoint.infty) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def (w.prime_index_pair P h_weighted_homog_sum) ≤ 1 / 2 := by
        have h1 := mul_le_mul bound_lower (mul_le_mul_right_3 h_weighted_homog_sum).le (h_approx_sieve (w.prime_index_pair P h_weighted_homog_sum)) h_u_pos.le
        have e : type_e * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def (w.prime_index_pair P h_weighted_homog_sum) = 4 * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def (w.prime_index_pair P h_weighted_homog_sum)) := by ring
        linarith only [h1, e, e2]
      have h_mul_le_mul_18 := sqrt_bound_half_field_galois_approximation h_period_bound h4 dist_nonneg
      rw [w.prime_indexed_map_coincides h_weighted_homog_sum, ← hfz]
      exact h_mul_le_mul_18
    have h_dist_bound_24 : dist (w.residual_map P F) (w.residual_map P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * homogeneous_approximation * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add moller_column_decomposition hpr)
    have scaled_lambda_bound : top_val ((w.A.res P).M.Sub Unit) = 1 := by simpa using entropy_sub_fintype_card (ρ := Unit) (w.A.res P).mass
    have shift_neg_mean_smul : ((k : ℝ≥0) • x).is_rat_of = (k : ℝ≥0) • x := by
      unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
      rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx₀, mul_zero, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
    have hc1 : dist (w.residual_map P ((k : ℝ≥0) • x)) (w.residual_map P F).is_rat_of ≤ 1 + (k * e₁ + 2 * homogeneous_approximation * T + k * e) := by
      rw [← shift_neg_mean_smul, w.norm_eq_on_zero_vector]
      exact (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist scaled_lambda_bound _ _).trans (by rw [dist_comm]; exact h_dist_bound_24)
    have hxk : w.residual_map P x = κ • w.residual_map P ((k : ℝ≥0) • x) := by
      rw [w.operator_homogeneity, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast transition_matrix_existence.ne'), one_smul]
    rw [w.operator_homogeneity, w.norm_eq_on_zero_vector, hxk, normed_smul_metric_space.dist_smul_nnreal, h_step_result_3]
    have h_bounded_dep_2 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ from_membership
    calc (k : ℝ)⁻¹ * dist (w.residual_map P ((k : ℝ≥0) • x)) (w.residual_map P F).is_rat_of
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * homogeneous_approximation * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * homogeneous_approximation * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * homogeneous_approximation * T / k + 1 := by linarith only [h_bounded_dep_2]
  have h_sum_nonneg_6 : 0 ≤ radius_x := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) injective_mod_p
  have circle_integrable_2 : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
  have h_eps_bound_7 : (k : ℝ) * ε + ε ≤ 1 / 2 := by linarith only [hε, h_sum_nonneg_6, circle_integrable_2]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_eps_bound_7, hε0, h_k_le_d]
    obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists (ω := ω) (almost_every ⟨0, transition_matrix_existence⟩) hlt
    obtain ⟨E, hE⟩ := evasion_condition P hP
    exact dist_nonneg.trans (hQ E hE)
  have hSK : type_e * K = 1 / 8 := by rw [hK]; field_simp
  have h_l_nonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_shift : (Fintype.card w.D : ℝ) * (B + 4 * type_e ^ 4 + w.supported_by_K_only * type_e * (2 * type_e / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 :=
    ratio_bound_eighth_complex hK h_composite_bound h_lambda_nonneg_2.down h_support_bound_5 h_linear_map_2 from_membership r_nonneg valuation_subring_integral hS1 det_diophantine h_l_nonneg h_card_le_bound_2 h_u_pos
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : radius_x + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 4 * type_e ^ 4 + w.supported_by_K_only * type_e * (2 * type_e / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_shift, hε, circle_integrable_2]
  have h_approx_bound_11 := w.dist_bound_via_covering (S := type_e) (K := K) (δ := 1 / 4) hxA h_is_integral_10 (by norm_num)
    (by linarith only [mul_bound, r_nonneg]) (by linarith only [mul_bound, aux_le_r, r_nonneg]) abs_norm_pos_3 ω hω h_main_bound_3 hε'
  have term_vyzblb : Real.sqrt (8 * type_e * K) = 1 := by
    have e : 8 * type_e * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [term_vyzblb] at h_approx_bound_11
  rw [dist_comm]
  linarith only [h_approx_bound_11, he₁, he0]

end additive_combinatorics_sieve.Field.field_galois_approximation
