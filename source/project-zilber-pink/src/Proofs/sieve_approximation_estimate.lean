module
public import Proofs.field_sieve_separation
public import Proofs.matroid_field_bridge
import Proofs.dist_linear_combination_bound
import Proofs.modular_construction_extension
public import Proofs.field_galois_approximation_4
import Proofs.modular_construction_bounds
import Proofs.covering_contraction_bounds
import Proofs.projection_module_properties
import Proofs.reduction_mod_prime_power
import Proofs.vojta_integral_functional
import Proofs.submodule_validity_measure
import Proofs.house_automorphism_invariance
import Proofs.zeta_frobenius_convergence
import Proofs.probabilistic_independence_4
import Proofs.projection_orth_decomp
import Proofs.weighted_prime_exception
import Proofs.shifted_step_subobject
import Proofs.lift_matrix_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem main_approximation_estimate_field_galois_approximation (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {n : ℕ} {T poly_bounded_at h_lo_nonneg τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (scaled_ker_projection : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, decreasing_truncated_sequence_prop n (b i)) (const_coeff_one : 1 ≤ poly_bounded_at)
    (b_le_approximation : ∀ i m μ, (b i m μ : ℝ) ≤ poly_bounded_at) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), scaled_ker_projection) m μ ≤ b (none, scaled_ker_projection) m μ ∧
      b (none, scaled_ker_projection) (m + 1) μ ≤ b (some (.inr j), scaled_ker_projection) m μ) {k : ℕ} (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b (none, scaled_ker_projection) m μ : ℝ) - b (some (.inr j), scaled_ker_projection) m μ ≠ 0 → μ ≤ poly_bounded_at ∧
      2 * μ / k ≤ (b (none, scaled_ker_projection) m μ : ℝ) - b (some (.inr j), scaled_ker_projection) m μ ∧
      (b (none, scaled_ker_projection) m μ : ℝ) - b (some (.inr j), scaled_ker_projection) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ scaled_ker_projection → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → saturation_set → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.monotone_predicate_le ω) (supported_by_k_3 : w.supported_by_K_only ≤ T)
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n), w.evasion_condition_field_sieve_construction_2 P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (u : 𝓞 L) (hu : ∀ v, scaled_ker_projection • u ≠ ((cN v : ℤ) : 𝓞 L)) (log_u_bound_2 : Real.log (1 + NumberField.house (u : L)) ≤ T)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective (fun v => (cN v : ZMod P)) ∧
      ∀ v, w.gamma_existence_2 P 1 (scaled_ker_projection • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)))
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k) (hg : ∀ v, D.g v = toF (modified_weights ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.finite_step_range_condition (D.z v)) (hD : ∀ v, w.conductor_sum (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n τ E V → dist (w.truncated_composition_in_kernel P (D.z v)) (w.omega_is_good.cone_module_from_family P n b
        (update_add_multiple_additive_combinatorics_sieve E (none, scaled_ker_projection) (some (.inr j), scaled_ker_projection) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : saturation_set → 𝓞 L} {τ₀ τ' radius_2 : ℝ} (v_bound : Loc V₀)
    (term_zzwcgh : probability_x (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.W.M.F} (hx₀ : x.step_mean = 0) (hxA : w.approximation_sequence x R B e)
    (hx : ω.weight_exception_sum_bound radius_2 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) →
      dist (w.truncated_composition_in_kernel P x) (w.omega_is_good.cone_module_from_family P n b E') ≤ e)
    (hε : radius_2 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (h_scaling_factor : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set (((scaled_ker_projection • u : 𝓞 L) : L), 1)).is_rat_of) x ≤ 3 * (e₁ + e) + 2 * poly_bounded_at * T / k + 10 := by
  classical
  have transition_matrix_existence : 0 < k := by omega
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast transition_matrix_existence
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.functional_nonneg (hfin ⟨0, transition_matrix_existence⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have r_nonneg : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, transition_matrix_existence⟩)
  have valuation_subring_integral : 0 ≤ T := by linarith only [hT]
  set a : 𝓞 L := scaled_ker_projection • u with ha
  set parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => modified_weights ((cN v : ℤ) : 𝓞 L) with h_cond
  have h_p_divides : ∀ v, parameterized_level_map v 0 0 = 1 ∧ parameterized_level_map v 0 1 = -((cN v : ℤ) : 𝓞 L) ∧ parameterized_level_map v 1 0 = 0 ∧ parameterized_level_map v 1 1 = 1 :=
    fun v => modular_construction_bounds.matrix_from_integer_explicit (cN v)
  set auxiliary_structure_analytic_functions_and_graded_rings : ℕ := Finset.univ.sup D.R with h_integrally_closed
  have d_r_le_aux : ∀ v, D.R v ≤ auxiliary_structure_analytic_functions_and_graded_rings := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => ((((cN v : ℤ) : 𝓞 L) : L) : OnePoint L) with hnd
  have c_choice_2 : Function.Injective fun v => (((cN v : ℤ) : 𝓞 L) : L) := by
    intro v v' h
    apply hc
    have h' : ((cN v : ℤ) : L) = ((cN v' : ℤ) : L) := by simpa using h
    exact_mod_cast h'
  have h_nd_injective : Function.Injective nd := fun v v' h => c_choice_2 (OnePoint.coe_injective h)
  set map_int_to_rat : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_shift_operator_def
  have h_witness_91 : ∀ v, map_int_to_rat (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_shift_operator_def, dif_pos hex]
    rw [h_nd_injective hex.choose_spec]
  have support_pair_eq : D.prime_power_vanishing.box_sum_over_finite_set (((a : 𝓞 L) : L), 1) = of_mem_x nd map_int_to_rat auxiliary_structure_analytic_functions_and_graded_rings (((a : 𝓞 L) : L) : OnePoint L) := by
    unfold of_mem_x
    rw [weighted_sum_via_enumeration D (Finset.univ.image nd) map_int_to_rat auxiliary_structure_analytic_functions_and_graded_rings nd (by simp) (fun v => by
      simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, hg, toF, modified_weights, hnd, matrix_step_filtration_foundations.scaled_y0]) (fun v => (h_witness_91 v).symm) d_r_le_aux]
    rfl
  have differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1 := by
    intro v
    rw [Matrix.det_fin_two, (h_p_divides v).1, (h_p_divides v).2.1, (h_p_divides v).2.2.1, (h_p_divides v).2.2.2]
    ring
  have hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0 := by
    intro v v' h_mul_self_sqrt h
    rw [(h_p_divides v).1, (h_p_divides v').2.1, (h_p_divides v).2.1, (h_p_divides v').1] at h
    apply h_mul_self_sqrt
    apply c_choice_2
    have h2 : ((cN v : ℤ) : 𝓞 L) = ((cN v' : ℤ) : 𝓞 L) := by linear_combination h
    simp only [h2]
  set Hc : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with h_continuous_on_2
  set jet_data_structure_analytic_stratification_jets : ℕ := ⌈NumberField.house ((a : 𝓞 L) : L)⌉₊ + 1 with h_h_le_u
  set Hn : ℕ := Hc * jet_data_structure_analytic_stratification_jets with h_hn_def
  have h_valuation_eq_one : 1 ≤ Hc := by omega
  have h_valuation_eq_3 : 1 ≤ jet_data_structure_analytic_stratification_jets := by omega
  have hn_ge_one : 1 ≤ Hn := one_le_mul h_valuation_eq_one h_valuation_eq_3
  have h_le_mul : (Hc : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_right Hc h_valuation_eq_3
  have h_jet_le_hn : (jet_data_structure_analytic_stratification_jets : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_left jet_data_structure_analytic_stratification_jets h_valuation_eq_one
  have hH : ∀ v i l, NumberField.house ((parameterized_level_map v i l : 𝓞 L) : L) ≤ Hn := by
    intro v i l
    obtain ⟨x, hx, hxc⟩ := modular_construction_bounds.scalar_matrix_entries_bounded (L := L) (cN v) i l
    change NumberField.house ((modified_weights ((cN v : ℤ) : 𝓞 L) i l : 𝓞 L) : L) ≤ Hn
    rw [hx, modular_construction_bounds.house_of_integer_is_abs]
    have h1 : x.natAbs ≤ Hc := hxc.trans (by
      rw [h_continuous_on_2]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)) 1)
    exact le_trans (by exact_mod_cast h1) h_le_mul
  have h_house_zero : 0 ≤ NumberField.house ((a : 𝓞 L) : L) := NumberField.house_nonneg _
  have hp₁ : NumberField.house ((a : 𝓞 L) : L) ≤ Hn := by
    refine le_trans ?_ h_jet_le_hn
    rw [h_h_le_u]
    push_cast
    linarith [Nat.le_ceil (NumberField.house ((a : 𝓞 L) : L))]
  have hp₂ : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast hn_ge_one
  have hoff : ∀ v, parameterized_level_map v 0 0 * a + parameterized_level_map v 0 1 * 1 ≠ 0 := by
    intro v h
    rw [(h_p_divides v).1, (h_p_divides v).2.1] at h
    exact hu v (by linear_combination h)
  have h_form_vanishes : ∀ v, linear_form_apply_field_galois_approximation (algebraMap (𝓞 L) L) (parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0 := by
    intro v
    simp [linear_form_apply_field_galois_approximation, (h_p_divides v).1, (h_p_divides v).2.1, hnd, matrix_step_filtration_foundations.scaled_y0]
  have h_finite_step_range : ∀ v, w.finite_step_range_condition (map_int_to_rat (nd v)) := fun v => by rw [h_witness_91]; exact hfin v
  have circle_integrable : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (map_int_to_rat (nd v)) auxiliary_structure_analytic_functions_and_graded_rings := fun v => by rw [h_witness_91]; exact (D.int v).mono (d_r_le_aux v)
  obtain ⟨hFf, h_extra_hypothesis_5, h_measurable_3, energy_minus_max_def, h_approx_sieve, h_sieve_bound_5, approximation_last_component⟩ := main_approximation_and_sieve_bound w parameterized_level_map differentiability_of_matrix_determinant hap hn_ge_one hH (p := (a, 1))
    isCoprime_one_right hp₁ hp₂ hoff nd h_form_vanishes map_int_to_rat h_finite_step_range circle_integrable (((a : 𝓞 L) : L) : OnePoint L) (by simp [matrix_step_filtration_foundations.scaled_y0])
  have h_finite_dim_4 := height_upper_bound_algebraic w parameterized_level_map differentiability_of_matrix_determinant hap hn_ge_one hH a (fun v => by simpa using hoff v) nd h_form_vanishes map_int_to_rat h_finite_step_range
    circle_integrable (((a : 𝓞 L) : L) : OnePoint L) (by simp [matrix_step_filtration_foundations.scaled_y0])
  set F := of_mem_x nd map_int_to_rat auxiliary_structure_analytic_functions_and_graded_rings (((a : 𝓞 L) : L) : OnePoint L) with h_theta_zero_linear
  rw [support_pair_eq]
  have aux_le_r : (auxiliary_structure_analytic_functions_and_graded_rings : ℝ) ≤ R := by
    obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, transition_matrix_existence⟩, Finset.mem_univ _⟩ D.R
    have e : (auxiliary_structure_analytic_functions_and_graded_rings : ℝ) = D.R v := by rw [h_integrally_closed, boolean_component_weight]
    rw [e]
    exact hR v
  have log_sup_bound : Real.log Hc ≤ T := modular_construction_bounds.log_fin_sup_natAbs_bound transition_matrix_existence cN nonvanishing_log_representation
  have log_height_bound_8 : NumberField.house ((a : 𝓞 L) : L) = NumberField.house (u : L) := sieve_extension_and_house_invariance.house_invariance_on_ring_of_integers scaled_ker_projection u
  have log_ceil_bound : Real.log jet_data_structure_analytic_stratification_jets ≤ T + 1 := modular_construction_bounds.log_ceil_bound_modular_construction_bounds h_house_zero (by rw [log_height_bound_8]; exact log_u_bound_2)
  have h_hc_nonneg : (0 : ℝ) < Hc := by exact_mod_cast h_valuation_eq_one
  have h_jet_property : (0 : ℝ) < jet_data_structure_analytic_stratification_jets := by exact_mod_cast h_valuation_eq_3
  have h_log_bound_48 : Real.log Hn ≤ 2 * T + 1 := by
    have e : (Hn : ℝ) = Hc * jet_data_structure_analytic_stratification_jets := by rw [h_hn_def]; push_cast; ring
    rw [e, Real.log_mul h_hc_nonneg.ne' h_jet_property.ne']
    linarith only [log_sup_bound, log_ceil_bound]
  have one_le_hn : (1 : ℝ) ≤ Hn := by exact_mod_cast hn_ge_one
  have h_h_pos : (0 : ℝ) < Hn := by linarith only [one_le_hn]
  obtain ⟨pure_shimura_bounds_composite_structure, pure_shimura_hypothesis⟩ : ∃ pure_shimura_bounds_composite_structure : ℝ, pure_shimura_bounds_composite_structure = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  have h_lambda_nonneg_3 : pure_shimura_bounds_composite_structure ^ 10 ≤ ω.Λ := by rw [pure_shimura_hypothesis]; exact hΛ
  have h_trichotomy : (auxiliary_structure_analytic_functions_and_graded_rings : ℝ) = 0 ∨ 1 ≤ (auxiliary_structure_analytic_functions_and_graded_rings : ℝ) := by
    rcases Nat.eq_zero_or_pos auxiliary_structure_analytic_functions_and_graded_rings with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have h_alg_independent_2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
  have h_l_nonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  obtain ⟨h_composite_bound, h_second_7, obtain_result_8, h_obtain_8, h_support_bound_5, hRS, h_card_le_bound, hL, h_nonneg_14, hL2, h_pow_le_17⟩ :=
    modular_construction_bounds.sequence_selector_def (by exact_mod_cast hk) h_trichotomy aux_le_r hB0 hT supported_by_k_3 h_l_nonneg h_alg_independent_2 hcard one_le_hn h_log_bound_48 h_house_zero hp₁ pure_shimura_hypothesis
  have h_u_pos : 0 < pure_shimura_bounds_composite_structure := by linarith only [h_composite_bound]
  have h_sum_eq_9 : ∑ v, w.conductor_sum (map_int_to_rat (nd v)) ≤ k * B := by
    calc ∑ v, w.conductor_sum (map_int_to_rat (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_witness_91]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have r_pow_nonneg : (0 : ℝ) ≤ auxiliary_structure_analytic_functions_and_graded_rings := Nat.cast_nonneg _
  have nonneg_product_3 : (0 : ℝ) ≤ k * auxiliary_structure_analytic_functions_and_graded_rings := mul_nonneg h_k_le_d.le r_pow_nonneg
  have alg_dep_matroid_closure : pure_shimura_bounds_composite_structure ≤ pure_shimura_bounds_composite_structure ^ 4 := le_self_pow₀ (by linarith only [h_composite_bound]) (by norm_num)
  have hDF : w.conductor_sum F ≤ 2 * pure_shimura_bounds_composite_structure ^ 4 := by
    have h := modular_construction_bounds.cube_le_pow_two h_support_bound_5 nonneg_product_3 h_second_7 h_pow_le_17 hL2
    linarith only [h_finite_dim_4, h_sum_eq_9, h, obtain_result_8, alg_dep_matroid_closure]
  have hm : lift_sum_formula (w.W.M.Sub Unit) = 1 := submodule_measure_validity.sub_unit_trivial _
  have step_mean_bound_2 : |F.step_mean| ≤ k * auxiliary_structure_analytic_functions_and_graded_rings := (h_extra_hypothesis_5.ball_bounds hm).2
  have height_sum_nonneg : 0 ≤ w.conductor_sum F := w.functional_nonneg hFf
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_step_result_2 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_kappa_ge_one : (κ : ℝ) ≤ 1 := by rw [h_step_result_2]; exact inv_le_one_of_one_le₀ from_membership
  have h_mem_ring : w.IsRat (κ • F.is_rat_of) (2 * auxiliary_structure_analytic_functions_and_graded_rings) (2 * pure_shimura_bounds_composite_structure ^ 4) := by
    refine ((Ext.IsRat.is_rat_of hFf h_extra_hypothesis_5).smul κ).mono ?_ ?_
    · rw [h_step_result_2, inv_mul_le_iff₀ h_k_le_d]
      linarith only [step_mean_bound_2]
    · have := mul_le_mul_of_nonneg_right h_kappa_ge_one height_sum_nonneg
      linarith only [this, hDF]
  have h_is_integral_14 : w.approximation_sequence (κ • F.is_rat_of) (2 * auxiliary_structure_analytic_functions_and_graded_rings) (2 * pure_shimura_bounds_composite_structure ^ 4) 0 := ⟨_, h_mem_ring, (dist_self _).le⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (8 * pure_shimura_bounds_composite_structure) := ⟨_, rfl⟩
  have abs_norm_pos_4 : 0 < K := by rw [hK]; positivity
  have hSK : pure_shimura_bounds_composite_structure * K = 1 / 8 := by rw [hK]; field_simp
  obtain ⟨q_expansion_image_ball, h_extra_bound_2⟩ : ∃ q_expansion_image_ball : ℝ, q_expansion_image_ball = 2 * pure_shimura_bounds_composite_structure * (pure_shimura_bounds_composite_structure + pure_shimura_bounds_composite_structure ^ 4) := ⟨_, rfl⟩
  have h_sum_bound_19 : ∀ T' : Finset (transcendental_witness L), ∑ q ∈ T', energy_minus_max_def q * w.normalized_log_norm_field_ext_galois_submodule q ≤ q_expansion_image_ball := by
    intro T'
    refine (h_sieve_bound_5 T').trans ?_
    have h1 := modular_construction_bounds.cube_le_pow_two h_support_bound_5 nonneg_product_3 h_second_7 h_nonneg_14 hL
    have h2 : ∑ v, w.conductor_sum (map_int_to_rat (nd v)) + w.supported_by_K_only * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 * Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings) ≤
        pure_shimura_bounds_composite_structure + pure_shimura_bounds_composite_structure ^ 4 := by linarith only [h1, h_sum_eq_9, obtain_result_8]
    have h3 : 2 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings ≤ 2 * pure_shimura_bounds_composite_structure := by linarith only [h_second_7]
    rw [h_extra_bound_2]
    calc 2 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * (∑ v, w.conductor_sum (map_int_to_rat (nd v)) + w.supported_by_K_only * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 * Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings))
        ≤ 2 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * (pure_shimura_bounds_composite_structure + pure_shimura_bounds_composite_structure ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * pure_shimura_bounds_composite_structure * (pure_shimura_bounds_composite_structure + pure_shimura_bounds_composite_structure ^ 4) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have c6_norm_bound : ∀ i : ℕ, i ≤ 6 → pure_shimura_bounds_composite_structure ^ i ≤ pure_shimura_bounds_composite_structure ^ 6 := fun i hi => pow_le_pow_right₀ (by linarith only [h_composite_bound]) hi
  have h_kernel_nonzero_8 := w.counting_bound_main hω energy_minus_max_def h_approx_sieve h_sum_bound_19 abs_norm_pos_4
  have main_conjunction_third_group_holds : ω.weight_exception_sum_bound (1 / 8) fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative, energy_minus_max_def (w.prime_index_pair P hP) < K := by
    refine prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) h_kernel_nonzero_8 ?_ (fun P _ h => h)
    rw [hK]
    refine modular_construction_bounds.ratio_bound_eight h_composite_bound h_lambda_nonneg_3 ?_
    have h1 : (Fintype.card w.D : ℝ) * q_expansion_image_ball ≤ pure_shimura_bounds_composite_structure * q_expansion_image_ball := mul_le_mul_of_nonneg_right h_card_le_bound (by rw [h_extra_bound_2]; positivity)
    have e : pure_shimura_bounds_composite_structure * (2 * pure_shimura_bounds_composite_structure * (pure_shimura_bounds_composite_structure + pure_shimura_bounds_composite_structure ^ 4)) = 2 * pure_shimura_bounds_composite_structure ^ 3 + 2 * pure_shimura_bounds_composite_structure ^ 6 := by ring
    rw [h_extra_bound_2] at h1 ⊢
    linarith only [h1, e, c6_norm_bound 3 (by norm_num), pow_nonneg h_u_pos.le 6]
  have weight_finset_sum := prime_weight_structure.weight_condition_finset_sum (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n), w.evasion_condition_field_sieve_construction_2 P n τ E V →
      dist (w.truncated_composition_in_kernel P (D.z v)) (w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, scaled_ker_projection) (some (.inr j), scaled_ker_projection)
        (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => almost_every v)
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := ω) hx weight_finset_sum) injective_mod_p) main_conjunction_third_group_holds
  have forall_approx_cond_d : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hg : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      first
        | exact IsGalois.card_aut_eq_finrank ℚ L
        | (rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L)
    rw [Fintype.card_prod, hg, ← w.card_D_eq_finrank]
    push_cast
    linarith only [hcard]
  have h_main_bound_2 : ω.weight_exception_sum_bound (radius_2 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P (κ • F.is_rat_of)) ≤ e₁ + e + 2 * poly_bounded_at * T / k + 1 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) cubic_diophantine_bound_for_helper_fn le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_membership⟩, next_witness⟩, mul_le_mul_right_6⟩
    have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hω hP
    have h7 := ω.prime_lower_bound_2 P hP
    obtain ⟨E, hE⟩ := evasion_condition P hP
    obtain ⟨E', h_extend, h_extend_modular⟩ := modular_construction_bounds.extend_modular_construction w P h_weighted_homog_sum h7 j scaled_ker_projection b hb heq V E hE u term_zzwcgh hτ' hτ
    obtain ⟨s, hsn, hsK⟩ := modular_construction_bounds.lift_integer_mod_prime_power w h_weighted_homog_sum n a
    have h_injective_14 : Function.Injective fun v => ((cN v : ℤ) : algebraic_closure_zmod P) := by
      intro v v' h
      apply next_witness.1
      apply (algebraMap (ZMod P) (algebraic_closure_zmod P)).injective
      simpa [map_intCast] using h
    set bilinear_form_nondegenerate_on_S : Fin k → OnePoint (algebraic_closure_zmod P) := fun v => (((cN v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) with h_not_diff
    have bilinear_injective : Function.Injective bilinear_form_nondegenerate_on_S := fun v v' h => h_injective_14 (OnePoint.coe_injective h)
    set z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F :=
      fun t => if h : ∃ v, bilinear_form_nondegenerate_on_S v = t then w.truncated_composition_in_kernel P (D.z h.choose) else 0 with hz_def
    have h_trace_eq_3 : ∀ v, z' (bilinear_form_nondegenerate_on_S v) = w.truncated_composition_in_kernel P (D.z v) := by
      intro v
      have hex : ∃ v', bilinear_form_nondegenerate_on_S v' = bilinear_form_nondegenerate_on_S v := ⟨v, rfl⟩
      simp only [hz_def, dif_pos hex]
      rw [bilinear_injective hex.choose_spec]
    have hz' : ∀ v, z' (bilinear_form_nondegenerate_on_S v) = w.field_map (w.prime_index_pair P h_weighted_homog_sum) (map_int_to_rat (nd v)) := by
      intro v
      rw [h_trace_eq_3, h_witness_91, w.rel_implies h_weighted_homog_sum]
    have h_q_plus_one_bound : Pairwise fun v v' => (w.prime_index_pair P h_weighted_homog_sum).1.ι (parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0) ≠ 0 := by
      intro v v' h_mul_self_sqrt h
      have e : parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 = ((cN v - cN v' : ℤ) : 𝓞 L) := by
        rw [(h_p_divides v).1, (h_p_divides v').2.1, (h_p_divides v).2.1, (h_p_divides v').1]
        push_cast
        ring
      rw [e, map_intCast] at h
      apply h_mul_self_sqrt
      apply h_injective_14
      have h' : ((cN v : ℤ) : algebraic_closure_zmod P) - ((cN v' : ℤ) : algebraic_closure_zmod P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h'
    have card_lower_bound_3 : ∀ v, (w.prime_index_pair P h_weighted_homog_sum).1.ι (parameterized_level_map v 0 0 * (a, (1 : 𝓞 L)).1 + parameterized_level_map v 0 1 * (a, (1 : 𝓞 L)).2) ≠ 0 := by
      intro v h
      have e : parameterized_level_map v 0 0 * (a, (1 : 𝓞 L)).1 + parameterized_level_map v 0 1 * (a, (1 : 𝓞 L)).2 = a - ((cN v : ℤ) : 𝓞 L) := by
        rw [(h_p_divides v).1, (h_p_divides v).2.1]
        ring
      rw [e] at h
      have h0 : w.gamma_existence_2 P 1 (a - ((cN v : ℤ) : 𝓞 L)) = 0 := (w.iota_vanishes_iff_vanishes h_weighted_homog_sum _).1 h
      rw [map_sub, w.reduction_of_integer_cast h_weighted_homog_sum] at h0
      exact next_witness.2 v (sub_eq_zero.1 h0)
    have h_lfa_vanishes : ∀ v, linear_form_apply_field_galois_approximation (w.prime_index_pair P h_weighted_homog_sum).1.ι (parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (bilinear_form_nondegenerate_on_S v)) = 0 := by
      intro v
      exact modular_construction_bounds.ring_hom_matrix_determinant_zero _ (cN v)
    have hs' : (matrix_step_filtration_foundations.scaled_y0 ((((s : ℤ) : algebraic_closure_zmod P)) : OnePoint (algebraic_closure_zmod P))).1 * w.ι P h_weighted_homog_sum (a, (1 : 𝓞 L)).2 =
        (matrix_step_filtration_foundations.scaled_y0 ((((s : ℤ) : algebraic_closure_zmod P)) : OnePoint (algebraic_closure_zmod P))).2 * w.ι P h_weighted_homog_sum (a, (1 : 𝓞 L)).1 := by
      change ((s : ℤ) : algebraic_closure_zmod P) * w.ι P h_weighted_homog_sum 1 = 1 * w.ι P h_weighted_homog_sum a
      rw [map_one, mul_one, one_mul]
      exact hsK
    have construction_bound := approximation_last_component (w.prime_index_pair P h_weighted_homog_sum) h_q_plus_one_bound card_lower_bound_3 bilinear_form_nondegenerate_on_S h_lfa_vanishes z' hz' _ hs'
    have hint' : ∀ t ∈ Finset.univ.image bilinear_form_nondegenerate_on_S, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z' t) auxiliary_structure_analytic_functions_and_graded_rings := by
      intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      rw [h_trace_eq_3]
      exact w.projection_preserves_integrality h_weighted_homog_sum ((D.int v).mono (d_r_le_aux v))
    have hfz : of_mem_x bilinear_form_nondegenerate_on_S z' auxiliary_structure_analytic_functions_and_graded_rings ((((s : ℤ) : algebraic_closure_zmod P)) : OnePoint (algebraic_closure_zmod P)) =
        one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) cN (fun v => w.truncated_composition_in_kernel P (D.z v)) s := by
      unfold of_mem_x
      rw [← zeta_equals_partial_zeta_bounded (P : ℕ) _ z' _ hint']
      unfold one_point_weighted_sum_probabilistic_independence_bounds
      rfl
    have valuation_cond : dist (w.truncated_composition_in_kernel P F) (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) cN (fun v => w.truncated_composition_in_kernel P (D.z v)) s) ^ 2 ≤
        4 * k * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def (w.prime_index_pair P h_weighted_homog_sum) := by
      rw [w.rel_implies h_weighted_homog_sum, ← hfz]
      exact construction_bound
    have hxs : dist (w.truncated_composition_in_kernel P x) (w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, scaled_ker_projection) (some (.inr j), scaled_ker_projection)
        ((s : ℤ) : ZMod ((P : ℕ) ^ n)))) ≤ e := by
      rw [hsn, ← h_extend_modular]
      exact hxP E' h_extend
    have hpr := dist_bound_linear_combination w P h_weighted_homog_sum h7 hT (hn P hP) j scaled_ker_projection forall_approx_cond_d b hb const_coeff_one b_le_approximation
      (fun i m μ h => ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (prime_lower_bound P hP)⟩) hint hk sieve_nonzero_cond
      E (by convert hE.1) cN next_witness.1 (fun v => D.z v) (fun v => h_membership v (Finset.mem_univ v) E hE) s x hxs
    have moller_column_decomposition : dist (w.truncated_composition_in_kernel P F) (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) cN (fun v => w.truncated_composition_in_kernel P (D.z v)) s) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def (w.prime_index_pair P h_weighted_homog_sum) ≤ 1 / 2 := by
        have h1 := mul_le_mul h_second_7 (mul_le_mul_right_6 h_weighted_homog_sum).le (h_approx_sieve _) h_u_pos.le
        have e2 : 4 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def (w.prime_index_pair P h_weighted_homog_sum) = 4 * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def (w.prime_index_pair P h_weighted_homog_sum)) := by ring
        linarith only [h1, hSK, e2]
      exact modular_construction_bounds.sqrt_bound_one valuation_cond h4 dist_nonneg
    have h_dist_bound_17 : dist (w.truncated_composition_in_kernel P F) (w.truncated_composition_in_kernel P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * poly_bounded_at * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add moller_column_decomposition hpr)
    have scaled_lambda_bound : lift_sum_formula ((w.A.res P).M.Sub Unit) = 1 := by simpa using entropy_sub_fintype_card (ρ := Unit) (w.A.res P).mass
    have shift_neg_mean_smul : ((k : ℝ≥0) • x).is_rat_of = (k : ℝ≥0) • x := by
      unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
      rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hx₀, mul_zero, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
    have hc1 : dist (w.truncated_composition_in_kernel P ((k : ℝ≥0) • x)) (w.truncated_composition_in_kernel P F).is_rat_of ≤ 1 + (k * e₁ + 2 * poly_bounded_at * T + k * e) := by
      rw [← shift_neg_mean_smul, w.projection_commutes_with_negation]
      exact (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist scaled_lambda_bound _ _).trans (by rw [dist_comm]; exact h_dist_bound_17)
    have hxk : w.truncated_composition_in_kernel P x = κ • w.truncated_composition_in_kernel P ((k : ℝ≥0) • x) := by
      rw [w.projection_is_homogeneous_nnreal, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast transition_matrix_existence.ne'), one_smul]
    rw [w.projection_is_homogeneous_nnreal, w.projection_commutes_with_negation, hxk, normed_smul_metric_space.dist_smul_nnreal, h_step_result_2]
    have h_bounded_dep : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ from_membership
    calc (k : ℝ)⁻¹ * dist (w.truncated_composition_in_kernel P ((k : ℝ≥0) • x)) (w.truncated_composition_in_kernel P F).is_rat_of
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * poly_bounded_at * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * poly_bounded_at * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * poly_bounded_at * T / k + 1 := by linarith only [h_bounded_dep]
  have h_sum_nonneg_5 : 0 ≤ radius_2 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) injective_mod_p
  have h_eps_bound_4 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, h_sum_nonneg_5, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_eps_bound_4, hε0, h_k_le_d]
    obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists (ω := ω) (almost_every ⟨0, transition_matrix_existence⟩) hlt
    obtain ⟨E, hE⟩ := evasion_condition P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_shift_2 : (Fintype.card w.D : ℝ) * (B + 2 * pure_shimura_bounds_composite_structure ^ 4 + w.supported_by_K_only * pure_shimura_bounds_composite_structure * (2 * pure_shimura_bounds_composite_structure / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    rw [hK]
    refine modular_construction_bounds.ratio_bound_eight h_composite_bound h_lambda_nonneg_3 ?_
    have e : w.supported_by_K_only * pure_shimura_bounds_composite_structure * (2 * pure_shimura_bounds_composite_structure / (1 / 4)) = w.supported_by_K_only * (8 * pure_shimura_bounds_composite_structure ^ 2) := by field_simp; ring
    have z_sub_x_ne_zero : w.supported_by_K_only * (8 * pure_shimura_bounds_composite_structure ^ 2) ≤ pure_shimura_bounds_composite_structure * (8 * pure_shimura_bounds_composite_structure ^ 2) := mul_le_mul_of_nonneg_right h_support_bound_5 (by positivity)
    have opaque_X_property_from_group_data : B + 2 * pure_shimura_bounds_composite_structure ^ 4 + w.supported_by_K_only * pure_shimura_bounds_composite_structure * (2 * pure_shimura_bounds_composite_structure / (1 / 4)) ≤ 11 * pure_shimura_bounds_composite_structure ^ 4 := by
      have g_inverse_lipschitz : pure_shimura_bounds_composite_structure * (8 * pure_shimura_bounds_composite_structure ^ 2) = 8 * pure_shimura_bounds_composite_structure ^ 3 := by ring
      have im_lower_bound_relaxation : pure_shimura_bounds_composite_structure ^ 3 ≤ pure_shimura_bounds_composite_structure ^ 4 := pow_le_pow_right₀ (by linarith only [h_composite_bound]) (by norm_num)
      linarith only [e, z_sub_x_ne_zero, g_inverse_lipschitz, im_lower_bound_relaxation, h_obtain_8, alg_dep_matroid_closure]
    have h1 := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data h_l_nonneg
    have h2 : (Fintype.card w.D : ℝ) * (11 * pure_shimura_bounds_composite_structure ^ 4) ≤ pure_shimura_bounds_composite_structure * (11 * pure_shimura_bounds_composite_structure ^ 4) :=
      mul_le_mul_of_nonneg_right h_card_le_bound (by positivity)
    have bounded_height_and_index_main_implication : pure_shimura_bounds_composite_structure * (11 * pure_shimura_bounds_composite_structure ^ 4) = 11 * pure_shimura_bounds_composite_structure ^ 5 := by ring
    linarith only [h1, h2, bounded_height_and_index_main_implication, c6_norm_bound 5 (by norm_num), pow_nonneg h_u_pos.le 6]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : radius_2 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 2 * pure_shimura_bounds_composite_structure ^ 4 + w.supported_by_K_only * pure_shimura_bounds_composite_structure * (2 * pure_shimura_bounds_composite_structure / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_shift_2, h_eps_bound_4, hε]
  have hfin := w.dist_bound_via_covering (S := pure_shimura_bounds_composite_structure) (K := K) (δ := 1 / 4) hxA h_is_integral_14 (by norm_num)
    (by linarith only [hRS, r_nonneg]) (by linarith only [hRS, aux_le_r]) abs_norm_pos_4 ω hω h_main_bound_2 hε'
  have term_uknuil : Real.sqrt (8 * pure_shimura_bounds_composite_structure * K) = 1 := by
    have e : 8 * pure_shimura_bounds_composite_structure * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [term_uknuil] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end additive_combinatorics_sieve.Field.field_galois_approximation
