module
public import Proofs.lattice_bound_sieve

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace spectral_character_approximation.global_zeta_properties
open additive_combinatorics_sieve entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem energy_bound_base_case {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h_ratio_in_oval : (hi / lo : ℝ) ≤ 19 / 10) {T₀ union_finset F₁ : A.M.F} (F₂ : Fin 2 → A.M.F)
    (hT : A.field_map P T₀ ⊞₂ A.field_map P union_finset = 0)
    (hF : ∀ v, A.field_map P F₁ ⊞₂ A.field_map P (F₂ v) = A.field_map P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : is_step_function_matrix_step_filtration_foundations y R) (hx : ∀ v, is_step_function_matrix_step_filtration_foundations (x v) R) {δ : ℝ} (h_directed : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.mk_step_function_data.local_energy_density (matrix_from_fin3 OnePoint.infty) y R - D.mk_step_function_data.sup_value)
    (h₂ : ∀ v : Fin 2, α₂ ≤ D.mk_step_function_data.local_energy_density (foldr_update ((v : ℕ) : ℤ)) (x v) R) (hb : -b ≤ ∑ w, inner_product_form (D.z w) union_finset)
    (hr : norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ≤ r) :
    ∑ v : ZMod P, integrated P D.mk_step_function_data v q ≤
      20 * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with kappa_def_2
  have h_log_ratio : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_nonneg_expression : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_log_ratio.le
  have h_kappa_mul_lo : κ * lo = hi := by rw [kappa_def_2]; field_simp
  have hr0 : 0 ≤ r := le_trans (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : Fin 2, ∑ w, integrated P D.mk_step_function_data w q ≤ κ * integrated P D.mk_step_function_data ((((v' : ℕ) : ℤ)) : ZMod P) q + o' := by
    intro v'
    set p : algebraic_closure_zmod P × algebraic_closure_zmod P := (a1_2 P ((((v' : ℕ) : ℤ)) : ZMod P), 1) with min_fac_def
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := filtration_from_basis P D.mk_step_function_data p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have term_odirzr : norm_from_origin H ≤ r := by
      have analyticity_hyp := z_function_equality P D.mk_step_function_data hp hp'
      have h1 : norm_from_origin H ^ 2 = norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 := by
        rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, hH, analyticity_hyp]
      have ha := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 H
      have hb' := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (D.mk_step_function_data.support_pair (0, 1))
      nlinarith
    have hI := cardinal_sum_lower_bound P D.mk_step_function_data hy q hp
    have complex_structure_sq := fiber_count_upper_bound P D.mk_step_function_data ((v' : ℕ) : ℤ) (hx v') hq
    have hpos := entropy_sum_bound_additive_combinatorics_sieve P D hp union_finset
    have h_tensor_in_box := normed_smul_metric_space.additive_pairing H (A.field_map P T₀) (A.field_map P union_finset)
    rw [hT, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3] at h_tensor_in_box
    have h_inner_add_le := normed_smul_metric_space.additive_pairing H (A.field_map P F₁) (A.field_map P (F₂ v'))
    rw [hF v'] at h_inner_add_le
    have hy1 : |inner_product_form H (A.field_map P y) - inner_product_form H (A.field_map P (hi • F₁))| ≤ norm_from_origin H * dist (A.field_map P y) (A.field_map P (hi • F₁)) :=
      normed_smul_metric_space.cross_inner_product_approx _ _ _
    have hx1 : |inner_product_form H (A.field_map P (x v')) - inner_product_form H (A.field_map P (lo • F₂ v'))| ≤
        norm_from_origin H * dist (A.field_map P (x v')) (A.field_map P (lo • F₂ v')) := normed_smul_metric_space.cross_inner_product_approx _ _ _
    have hdy : dist (A.field_map P y) (A.field_map P (hi • F₁)) ≤ δ := le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.restriction_is_contraction P _ _) h_directed
    have hdx : dist (A.field_map P (x v')) (A.field_map P (lo • F₂ v')) ≤ δ :=
      le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.restriction_is_contraction P _ _) (hxd v')
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, normed_smul_metric_space.inner_smul_right_normed_cone_structure] at hy1
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul] at hdy
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, normed_smul_metric_space.inner_smul_right_normed_cone_structure] at hx1
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul] at hdx
    have hny : norm_from_origin H * dist (A.field_map P y) (hi • A.field_map P F₁) ≤ r * δ :=
      mul_le_mul term_odirzr hdy dist_nonneg hr0
    have hnx : norm_from_origin H * dist (A.field_map P (x v')) (lo • A.field_map P (F₂ v')) ≤ r * δ :=
      mul_le_mul term_odirzr hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * inner_product_form H (A.field_map P (F₂ v')) ≥ α₂ - integrated P D.mk_step_function_data ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * inner_product_form H (A.field_map P (F₂ v')) ≥
        κ * (α₂ - integrated P D.mk_step_function_data ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc h_nonneg_expression
      rw [← h_kappa_mul_lo]; nlinarith [this]
    have hbt : inner_product_form H (A.field_map P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * inner_product_form H (A.field_map P F₁) ≤ (hi : ℝ) * (b - inner_product_form H (A.field_map P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, complex_structure_sq, hy2, hny, hc', ha]
  have drop_first_var_aeval : ∑ w, integrated P D.mk_step_function_data w q ≤ κ * integrated P D.mk_step_function_data 0 q + o' := by simpa using key 0
  have ceiling_quotient_formula : ∑ w, integrated P D.mk_step_function_data w q ≤ κ * integrated P D.mk_step_function_data 1 q + o' := by simpa using key 1
  have height_zero_one_bound_2 : (0 : ZMod P) ≠ 1 := by
    haveI : Fact (1 < (P : ℕ)) := ⟨P.2.one_lt⟩
    exact zero_ne_one
  have h_sum_eq_3 : integrated P D.mk_step_function_data 0 q + integrated P D.mk_step_function_data 1 q ≤ ∑ w, integrated P D.mk_step_function_data w q := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({0, 1} : Finset (ZMod P)))
      (fun w _ _ => z_function_nonneg P D.mk_step_function_data w q)
    rwa [Finset.sum_pair height_zero_one_bound_2] at this
  have hm0 := z_function_nonneg P D.mk_step_function_data 0 q
  have hm1 := z_function_nonneg P D.mk_step_function_data 1 q
  have hmax : o' ≤ max o' 0 := le_max_left _ _
  rcases le_total (integrated P D.mk_step_function_data 0 q) (integrated P D.mk_step_function_data 1 q) with h | h
  · have := mul_le_mul_of_nonneg_right h_ratio_in_oval hm0
    linarith
  · have := mul_le_mul_of_nonneg_right h_ratio_in_oval hm1
    linarith

theorem energy_bound_inductive_step {k : ℕ} (hk : 1 ≤ k) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (h_step_filtration : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M (k + 1))
    (derivation_structure_standard_etale_charts : Fin 2 → matrix_step_filtration_foundations.matrix_step_function_data_structure A.M (k + 1))
    (hgi : ∀ w : Fin k, h_step_filtration.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, h_step_filtration.z w.castSucc = D.z w)
    (h_ev_eq : ∀ w : Fin k, h_step_filtration.R w.castSucc = D.R w)
    (coeff_eval_eq : ∀ v (w : Fin k), (derivation_structure_standard_etale_charts v).g w.castSucc = D.g w) (evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ v (w : Fin k), (derivation_structure_standard_etale_charts v).z w.castSucc = D.z w)
    (mul_inv_cancel_2 : ∀ v (w : Fin k), (derivation_structure_standard_etale_charts v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) (h_ratio_in_oval : (hi / lo : ℝ) ≤ 19 / 10)
    {T₀ union_finset F₁ : A.M.F} (F₂ : Fin 2 → A.M.F) (hT : A.field_map P T₀ ⊞₂ A.field_map P union_finset = 0)
    (hF : ∀ v, A.field_map P F₁ ⊞₂ A.field_map P (F₂ v) = A.field_map P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : is_step_function_matrix_step_filtration_foundations y R) (hx : ∀ v, is_step_function_matrix_step_filtration_foundations (x v) R)
    (h_last_map : h_step_filtration.g (Fin.last k) = matrix_from_fin3 OnePoint.infty) (h_place_bound_2 : h_step_filtration.z (Fin.last k) = y)
    (coeff_bound_3 : h_step_filtration.R (Fin.last k) = R)
    (hgl : ∀ v : Fin 2, (derivation_structure_standard_etale_charts v).g (Fin.last k) = foldr_update ((v : ℕ) : ℤ)) (h_eval_vanishes : ∀ v, (derivation_structure_standard_etale_charts v).z (Fin.last k) = x v)
    (radius_bound : ∀ v, (derivation_structure_standard_etale_charts v).R (Fin.last k) = R)
    {δ : ℝ} (h_directed : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {variance_bound_structured_weight_definitions D₁ m₁ m₂ err : ℝ} (h_sum_bound_3 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * norm_from_origin (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * variance_bound_structured_weight_definitions + err)
    (hh : norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * variance_bound_structured_weight_definitions - 2 * k * D₁ + err)
    (hinf : (k : ℝ) ^ 2 * variance_bound_structured_weight_definitions + 2 * k * hi * m₁ - err ≤ norm_from_origin (h_step_filtration.mk_step_function_data.support_pair (0, 1)) ^ 2)
    (boolean_component_weight : ∀ v, (k : ℝ) ^ 2 * variance_bound_structured_weight_definitions - 2 * k * D₁ + 2 * k * lo * m₂ - err ≤ norm_from_origin ((derivation_structure_standard_etale_charts v).mk_step_function_data.support_pair (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, inner_product_form (D.z w) union_finset)
    (h_y_pow_ne_zero : norm_from_origin y ^ 2 ≤ err) (hxn : ∀ v, norm_from_origin (x v) ^ 2 ≤ err) (hδ : δ * norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ≤ err) :
    ∑ v : ZMod P, integrated P D.mk_step_function_data v q ≤ 300 * err := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have h_log_ratio : (0 : ℝ) < lo := by exact_mod_cast hlo
  have log_ratio_bound_snd : (0 : ℝ) < hi := lt_of_lt_of_le h_log_ratio (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have transfer_prop_a : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) with h_r_def
  have h_descent_approx : 0 ≤ variance_bound_structured_weight_definitions + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * variance_bound_structured_weight_definitions + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * variance_bound_structured_weight_definitions + err) / (k : ℝ) ^ 2 := div_nonneg this transfer_prop_a.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * variance_bound_structured_weight_definitions + err) / (k : ℝ) ^ 2 := this
      _ = variance_bound_structured_weight_definitions + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, norm_from_origin (D.z w) ≤ Real.sqrt (variance_bound_structured_weight_definitions + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : norm_from_origin (D.z w) ^ 2 ≤ variance_bound_structured_weight_definitions + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc norm_from_origin (D.z w) ^ 2 = ((k : ℝ) ^ 2 * norm_from_origin (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * variance_bound_structured_weight_definitions + err) / (k : ℝ) ^ 2 := by gcongr
        _ = variance_bound_structured_weight_definitions + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)] at h3
  have main_theorem_assembly_3 := discriminant_bound_quarter_sq D hζ hp
  rw [Real.sq_sqrt h_descent_approx] at main_theorem_assembly_3
  have h_c_bound_3 : D.mk_step_function_data.sup_value ≤ ((k : ℝ) ^ 2 * variance_bound_structured_weight_definitions + err - r ^ 2) / 2 := by
    have : (k : ℝ) ^ 2 * (variance_bound_structured_weight_definitions + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * variance_bound_structured_weight_definitions + err := by field_simp
    rw [this] at main_theorem_assembly_3
    exact main_theorem_assembly_3
  have hci := discriminant_increment_inequality D h_step_filtration hgi hzi h_ev_eq hp
  rw [h_last_map, h_place_bound_2, coeff_bound_3] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 2 * err ≤ D.mk_step_function_data.local_energy_density (matrix_from_fin3 OnePoint.infty) y R - D.mk_step_function_data.sup_value := by
    nlinarith [hci, hinf, h_y_pow_ne_zero, h_c_bound_3]
  have h₂ : ∀ w : Fin 2, (k : ℝ) * lo * m₂ - 2 * err ≤ D.mk_step_function_data.local_energy_density (foldr_update ((w : ℕ) : ℤ)) (x w) R := by
    intro w
    have h_s_c_ne_zero := discriminant_increment_inequality D (derivation_structure_standard_etale_charts w) (coeff_eval_eq w) (evaluation_degree_bound_weighted_homogeneity_evaluation_integral w) (mul_inv_cancel_2 w) hp
    rw [hgl w, h_eval_vanishes w, radius_bound w] at h_s_c_ne_zero
    nlinarith [h_s_c_ne_zero, boolean_component_weight w, hxn w, hh]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, inner_product_form (D.z w) union_finset := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ log_ratio_bound_snd]
    linarith [hb]
  have key := energy_bound_base_case P D hlo hlh h_ratio_in_oval F₂ hT hF hq x hy hx h_directed hxd h₁ h₂ hb' le_rfl
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 2 * err) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) + (1 + (hi / lo : ℝ)) * δ * r ≤ 15 * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) = k * hi * m₂ - (hi / lo : ℝ) * (2 * err) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', h_sum_bound_3, mul_le_mul_of_nonneg_right h_ratio_in_oval h_sum_bound_3]
  calc ∑ v : ZMod P, integrated P D.mk_step_function_data v q ≤ 20 * max _ 0 := key
    _ ≤ 20 * (15 * err) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le ho (by positivity)
    _ = 300 * err := by ring

end spectral_character_approximation.global_zeta_properties
