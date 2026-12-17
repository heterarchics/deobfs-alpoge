module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_pairing_reduction
public import Proofs.field_volume_ratio_bound
public import Proofs.prime_field_specialization
public import Proofs.reduction_map_monotonicity
public import Proofs.projection_norm_lipschitz

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

variable {D}

theorem error_bound_ratio : D.def_height_bounds_and_constructions_2.sup_value ≤ (D.cur.k * D.theta_automorphic_forms.D₁ + D.cur.err) / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) := by
  have hA : 0 ≤ D.theta_automorphic_forms.scaled_power_matrix := le_trans g.beta_pos_x.le D.theta_automorphic_forms.beta_le_complexity
  have h1 := S.res.volume_ratio_bound D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.error_bound_ratio (by positivity))

variable (D) in
theorem squared_norm_bound (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.mk_step_function_data.support_pair q).is_rat_of) (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    norm_from_origin D.def_height_bounds_and_constructions_2 ^ 2 ≤ norm_from_origin (S.residual_map x) ^ 2 + (norm_from_origin (S.residual_map x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hξ : norm_from_origin D.def_height_bounds_and_constructions_2 = norm_from_origin (D.cur.D.mk_step_function_data.support_pair q) / ((D.cur.k : ℝ) * (D.theta_automorphic_forms.scaled_power_matrix.toNNReal : ℝ)) := by
    rw [lattice_search_data.def_height_bounds_and_constructions_2, reduction_data_field_valuation_galois.scaled_section_norm, reduction_data_field_valuation_galois.specialization_eq_scaled_section_coefficient_bounds_3 _ _ hq]
  have h_main_bound_3 : norm_from_origin (S.residual_map x) = norm_from_origin x := (S.res.restriction_preserves_invariants x).2
  rw [hξ, h_main_bound_3]
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hβ : 0 < g.β := g.beta_pos_x
  have h_key_result_3 : g.β ≤ D.theta_automorphic_forms.scaled_power_matrix := D.theta_automorphic_forms.beta_le_complexity
  have h_poly_coeff_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le hβ h_key_result_3
  have h_chart_def : ((D.theta_automorphic_forms.scaled_power_matrix.toNNReal : ℝ)) = D.theta_automorphic_forms.scaled_power_matrix := Real.coe_toNNReal _ h_poly_coeff_nonneg.le
  have hk : (1 : ℝ) ≤ D.cur.k := by
    rw [D.cur.hk]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h1 : norm_from_origin (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.mk_step_function_data.support_pair q).is_rat_of) ≤ norm_from_origin (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) + g.β / sc.T ^ 9 := by
    unfold norm_from_origin
    have h2 := dist_triangle (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.mk_step_function_data.support_pair q).is_rat_of) (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) 0
    linarith
  rw [normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.norm_smul_nnreal, h_chart_def] at h1
  push_cast at h1
  have hsq : norm_from_origin (D.cur.D.mk_step_function_data.support_pair q) ≤ norm_from_origin (D.cur.D.mk_step_function_data.support_pair q).is_rat_of + |(D.cur.D.mk_step_function_data.support_pair q).step_mean| := by
    unfold norm_from_origin
    rw [← entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function.dist_eq_abs_val (W := w.W) (D.cur.D.mk_step_function_data.support_pair q)]
    have := dist_triangle (D.cur.D.mk_step_function_data.support_pair q) (D.cur.D.mk_step_function_data.support_pair q).is_rat_of 0
    rw [dist_comm (D.cur.D.mk_step_function_data.support_pair q) (D.cur.D.mk_step_function_data.support_pair q).is_rat_of] at this
    linarith
  have hF0 : 0 ≤ norm_from_origin (D.cur.D.mk_step_function_data.support_pair q) := dist_nonneg
  have hm := D.cur.mean q hq
  rw [h_chart_def]
  have hc0 : 0 ≤ norm_from_origin (D.cur.D.mk_step_function_data.support_pair q).is_rat_of := dist_nonneg
  have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin x := dist_nonneg
  generalize norm_from_origin (D.cur.D.mk_step_function_data.support_pair q) = F at hsq hF0 ⊢
  generalize norm_from_origin (D.cur.D.mk_step_function_data.support_pair q).is_rat_of = c at hsq h1 hc0
  generalize (D.cur.D.mk_step_function_data.support_pair q).step_mean = μ at hsq hm
  generalize norm_from_origin x = n at h1 quadratic_form_real_part_nonnegativity ⊢
  generalize (D.cur.k : ℝ) = K at hk h1 hm ⊢
  generalize D.theta_automorphic_forms.scaled_power_matrix = A at h_key_result_3 h_poly_coeff_nonneg h1 ⊢
  have hK0 : 0 < K := by linarith
  have he0 : 0 < (sc.T ^ 9)⁻¹ := by positivity
  have h_exp_nonneg_2 : sc.T ^ (-8 : ℤ) = sc.T * (sc.T ^ 9)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  have he1 : (sc.T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_growth_bound_7 : g.β / sc.T ^ 9 ≤ A * (sc.T ^ 9)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h_key_result_3 he0.le
  have beta_bound_5 : g.β / sc.T ^ 100 ≤ A * (sc.T ^ 9)⁻¹ :=
    le_trans (div_le_div_of_nonneg_left hβ.le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) h_growth_bound_7
  generalize (sc.T ^ 9)⁻¹ = e at he0 h_exp_nonneg_2 he1 h_growth_bound_7 beta_bound_5
  have hc1 : c ≤ K * A * (n + e) := by
    have h3 : c = K * (K⁻¹ * c) := by field_simp
    rw [h3]
    have h4 : K⁻¹ * c ≤ A * (n + e) := by nlinarith
    calc K * (K⁻¹ * c) ≤ K * (A * (n + e)) := mul_le_mul_of_nonneg_left h4 hK0.le
      _ = K * A * (n + e) := by ring
  have hμ1 : |μ| ≤ K * A * e := by
    calc |μ| ≤ K * g.β / sc.T ^ 100 := hm
      _ = K * (g.β / sc.T ^ 100) := by ring
      _ ≤ K * (A * e) := mul_le_mul_of_nonneg_left beta_bound_5 hK0.le
      _ = K * A * e := by ring
  have hS : 0 < K * A := by positivity
  rw [div_pow, div_le_iff₀ (by positivity), h_exp_nonneg_2]
  have hu : F ^ 2 ≤ (K * A) ^ 2 * (n + 2 * e) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hF0 (by nlinarith) 2
  have v_le_bound_expr : (n + 2 * e) ^ 2 ≤ n ^ 2 + (n + 1) * (sc.T * e) := by
    nlinarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ n * e),
      mul_le_mul_of_nonneg_right hT he0.le]
  nlinarith [mul_le_mul_of_nonneg_left v_le_bound_expr (by positivity : 0 ≤ (K * A) ^ 2)]

theorem height_squared_inequality (u : 𝓞 L) (hu : ∀ v', D.theta_automorphic_forms.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + u * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x) :
    norm_from_origin D.def_height_bounds_and_constructions_2 ^ 2 ≤ norm_from_origin (S.residual_map x) ^ 2 + (norm_from_origin (S.residual_map x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((((D.theta_automorphic_forms.τ • u : 𝓞 L)) : L), (1 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  exact D.squared_norm_bound _ hq x (D.cur.h_house_bound_8 u hu hh V₀ v_bound_2 hpr x hx)

theorem height_bound_with_swap (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ)) D.theta_automorphic_forms.V x) :
    norm_from_origin D.def_height_bounds_and_constructions_2 ^ 2 ≤ norm_from_origin (S.residual_map x) ^ 2 + (norm_from_origin (S.residual_map x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((1 : L), (0 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  exact D.squared_norm_bound _ hq x (D.cur.galois_approx_bound_4 x hx)

end lattice_search_data

end spectral_character_approximation.lattice_approximation_and_height_bounds
