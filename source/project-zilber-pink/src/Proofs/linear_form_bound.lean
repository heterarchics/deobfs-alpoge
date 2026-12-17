module

public import Proofs.fiber_count_bound
public import Proofs.entropy_sum_bounds
import Proofs.joint_measure_shifts

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem sum_bound_final {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (h_theta_le_bound : θ ≤ 1) (h_ratio_in_oval : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ union_finset F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.field_map P T₀ ⊞₂ A.field_map P union_finset = 0)
    (hF : ∀ v, A.field_map P F₁ ⊞₂ A.field_map P (F₂ v) = A.field_map P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : is_step_function_matrix_step_filtration_foundations y R) (hx : ∀ v, is_step_function_matrix_step_filtration_foundations (x v) R) {δ : ℝ} (h_directed : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.prime_power_vanishing.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - D.prime_power_vanishing.digit_weighted_with_piecewise_gamma)
    (h₂ : ∀ v, α₂ ≤ D.prime_power_vanishing.local_energy_density (foldr_update (u v)) (x v) R) (hb : -b ≤ ∑ w, fin_sum_inclusion (D.z w) union_finset)
    (hr : p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ r) (v : ZMod P) :
    integrated P D.prime_power_vanishing v q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with kappa_def_2
  have h_log_ratio : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_nonneg_expression : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_log_ratio.le
  have h_kappa_mul_lo : κ * lo = hi := by rw [kappa_def_2]; field_simp
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_directed
  have hr0 : 0 ≤ r := le_trans (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : ZMod P, ∑ w, integrated P D.prime_power_vanishing w q ≤ κ * integrated P D.prime_power_vanishing v' q + o' := by
    intro v'
    set p : algebraic_closure_zmod P × algebraic_closure_zmod P := (a1_2 P v', 1) with min_fac_def
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := filtration_from_basis P D.prime_power_vanishing p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have term_cwfroh : p_adic_norm_formula H ≤ r := by
      have analyticity_hyp_2 := z_function_equality P D.prime_power_vanishing hp hp'
      have h1 : p_adic_norm_formula H ^ 2 = p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 := by
        rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, hH, analyticity_hyp_2]
      have ha := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 H
      have hb' := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (D.prime_power_vanishing.box_sum_over_finite_set (0, 1))
      nlinarith
    have hI := cardinal_sum_lower_bound P D.prime_power_vanishing hy q hp
    have complex_structure_sq := fiber_count_upper_bound P D.prime_power_vanishing (u v') (hx v') hq
    rw [hu v'] at complex_structure_sq
    have hpos := entropy_sum_bound_additive_combinatorics_sieve P D hp union_finset
    have h_tensor_in_box := normed_smul_metric_space.additive_pairing H (A.field_map P T₀) (A.field_map P union_finset)
    rw [hT, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3] at h_tensor_in_box
    have h_inner_add_le := normed_smul_metric_space.additive_pairing H (A.field_map P F₁) (A.field_map P (F₂ v'))
    rw [hF v'] at h_inner_add_le
    have hy1 : |fin_sum_inclusion H (A.field_map P y) - fin_sum_inclusion H (A.field_map P (hi • F₁))| ≤ p_adic_norm_formula H * dist (A.field_map P y) (A.field_map P (hi • F₁)) :=
      normed_smul_metric_space.cross_inner_product_approx _ _ _
    have hx1 : |fin_sum_inclusion H (A.field_map P (x v')) - fin_sum_inclusion H (A.field_map P (lo • F₂ v'))| ≤
        p_adic_norm_formula H * dist (A.field_map P (x v')) (A.field_map P (lo • F₂ v')) := normed_smul_metric_space.cross_inner_product_approx _ _ _
    have hdy : dist (A.field_map P y) (A.field_map P (hi • F₁)) ≤ δ := le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.map_is_lipschitz_one_lattice_configuration_box_element P _ _) h_directed
    have hdx : dist (A.field_map P (x v')) (A.field_map P (lo • F₂ v')) ≤ δ := le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.map_is_lipschitz_one_lattice_configuration_box_element P _ _) (hxd v')
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.inner_smul_right_normed_cone_structure] at hy1
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x] at hdy
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.inner_smul_right_normed_cone_structure] at hx1
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x] at hdx
    have hny : p_adic_norm_formula H * dist (A.field_map P y) (hi • A.field_map P F₁) ≤ r * δ :=
      mul_le_mul term_cwfroh hdy dist_nonneg hr0
    have hnx : p_adic_norm_formula H * dist (A.field_map P (x v')) (lo • A.field_map P (F₂ v')) ≤ r * δ :=
      mul_le_mul term_cwfroh hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * fin_sum_inclusion H (A.field_map P (F₂ v')) ≥ α₂ - integrated P D.prime_power_vanishing v' q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * fin_sum_inclusion H (A.field_map P (F₂ v')) ≥ κ * (α₂ - integrated P D.prime_power_vanishing v' q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc h_nonneg_expression
      rw [← h_kappa_mul_lo]; nlinarith [this]
    have hbt : fin_sum_inclusion H (A.field_map P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * fin_sum_inclusion H (A.field_map P F₁) ≤ (hi : ℝ) * (b - fin_sum_inclusion H (A.field_map P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, complex_structure_sq, hy2, hny, hc', ha]
  obtain ⟨eval_theta, -, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image Finset.univ (fun w => integrated P D.prime_power_vanishing w q) Finset.univ_nonempty
  set m := integrated P D.prime_power_vanishing eval_theta q with hm
  have hm0 : 0 ≤ m := z_function_nonneg P D.prime_power_vanishing eval_theta q
  have hsum : ((P : ℕ) : ℝ) * m ≤ ∑ w, integrated P D.prime_power_vanishing w q := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => exists_orthogonal_nilpotent_element w hw
    rwa [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have boolean_component_weight : integrated P D.prime_power_vanishing v q ≤ ∑ w, integrated P D.prime_power_vanishing w q :=
    Finset.single_le_sum (fun w _ => z_function_nonneg P D.prime_power_vanishing w q) (Finset.mem_univ v)
  have hk := key eval_theta
  have h_card_le_m_2 : κ * m ≤ ((P : ℕ) : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right h_ratio_in_oval hm0
  set M := max o' 0 with hM
  have valuation_int_part_max_zero : o' ≤ M := le_max_left _ _
  have omega1_relation : 0 ≤ M := le_max_right _ _
  have h_eval_zero : ((P : ℕ) : ℝ) * m * θ ≤ M := by nlinarith
  have p_eq_maximal_ideal : ((P : ℕ) : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_fderiv_bound : ((P : ℕ) : ℝ) * (1 - θ) * m ≤ ((P : ℕ) : ℝ) * m := by
    nlinarith [mul_nonneg (mul_nonneg hP0 hθ.le) hm0]
  have : (1 + 1 / θ) * M = M / θ + M := by field_simp; ring
  rw [this]
  linarith

end additive_combinatorics_sieve
