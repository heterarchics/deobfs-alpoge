module

public import Proofs.fiber_count_cardinality_bound
public import Proofs.step_function_entropy_bound
import Proofs.joint_measure_shifts

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem sum_bound_final {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (h_theta_le_bound_2 : θ ≤ 1) (h_ratio_in_oval : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ union_finset F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.field_map P T₀ ⊞₂ A.field_map P union_finset = 0)
    (hF : ∀ v, A.field_map P F₁ ⊞₂ A.field_map P (F₂ v) = A.field_map P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : is_step_function_matrix_step_filtration_foundations y R) (hx : ∀ v, is_step_function_matrix_step_filtration_foundations (x v) R) {δ : ℝ} (h_directed : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.mk_step_function_data.local_energy_density (matrix_from_fin3 OnePoint.infty) y R - D.mk_step_function_data.sup_value)
    (h₂ : ∀ v, α₂ ≤ D.mk_step_function_data.local_energy_density (foldr_update (u v)) (x v) R) (hb : -b ≤ ∑ w, inner_product_form (D.z w) union_finset)
    (hr : norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ≤ r) (v : ZMod P) :
    integrated P D.mk_step_function_data v q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with kappa_def_2
  have h_log_ratio : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_nonneg_expression : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_log_ratio.le
  have h_kappa_mul_lo : κ * lo = hi := by rw [kappa_def_2]; field_simp
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_directed
  have hr0 : 0 ≤ r := le_trans (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : ZMod P, ∑ w, integrated P D.mk_step_function_data w q ≤ κ * integrated P D.mk_step_function_data v' q + o' := by
    intro v'
    set p : algebraic_closure_zmod P × algebraic_closure_zmod P := (a1_2 P v', 1) with min_fac_def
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
    have complex_structure_sq := fiber_count_upper_bound P D.mk_step_function_data (u v') (hx v') hq
    rw [hu v'] at complex_structure_sq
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
    have hdx : dist (A.field_map P (x v')) (A.field_map P (lo • F₂ v')) ≤ δ := le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.restriction_is_contraction P _ _) (hxd v')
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
    have hc : (lo : ℝ) * inner_product_form H (A.field_map P (F₂ v')) ≥ α₂ - integrated P D.mk_step_function_data v' q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * inner_product_form H (A.field_map P (F₂ v')) ≥ κ * (α₂ - integrated P D.mk_step_function_data v' q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc h_nonneg_expression
      rw [← h_kappa_mul_lo]; nlinarith [this]
    have hbt : inner_product_form H (A.field_map P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * inner_product_form H (A.field_map P F₁) ≤ (hi : ℝ) * (b - inner_product_form H (A.field_map P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, complex_structure_sq, hy2, hny, hc', ha]
  obtain ⟨perm_action_def, -, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image Finset.univ (fun w => integrated P D.mk_step_function_data w q) Finset.univ_nonempty
  set m := integrated P D.mk_step_function_data perm_action_def q with hm
  have hm0 : 0 ≤ m := z_function_nonneg P D.mk_step_function_data perm_action_def q
  have hsum : ((P : ℕ) : ℝ) * m ≤ ∑ w, integrated P D.mk_step_function_data w q := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => exists_orthogonal_nilpotent_element w hw
    rwa [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have boolean_component_weight : integrated P D.mk_step_function_data v q ≤ ∑ w, integrated P D.mk_step_function_data w q :=
    Finset.single_le_sum (fun w _ => z_function_nonneg P D.mk_step_function_data w q) (Finset.mem_univ v)
  have hk := key perm_action_def
  have h_card_le_m : κ * m ≤ ((P : ℕ) : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right h_ratio_in_oval hm0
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
