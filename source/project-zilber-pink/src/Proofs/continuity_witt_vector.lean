import Proofs.witt_vector_properties

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair transported_element)

namespace analytic_bounds_and_unit_det

variable {p : ℕ} [Fact p.Prime]

theorem identity_matrix_nonvanishing (σ : Type) [Fintype σ] [DecidableEq σ] : matrix_factorization_of_submodule (1 : Matrix σ σ (witt_vector_over_Zp p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (witt_vector_over_Zp p)) α l).coeff 0) = fun α => Pi.single α (1 : probabilistic_independence_bounds.positive_valuation_set p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold matrix_factorization_of_submodule
  rw [key]
  convert (Pi.basisFun (probabilistic_independence_bounds.positive_valuation_set p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem t_le_zero_of_bounded_by_linear_plus_quadratic {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem dist_fn_continuous_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y x' y' : X) {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |fin_sum_inclusion x y - fin_sum_inclusion x' y'| ≤ p_adic_norm_formula x * ε + (p_adic_norm_formula y + ε) * ε := by
  have first : |fin_sum_inclusion x y - fin_sum_inclusion x y'| ≤ p_adic_norm_formula x * ε :=
    (cross_inner_product_approx x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (norm_nonneg_normed_cone_structure_3 x))
  have hny : p_adic_norm_formula y' ≤ p_adic_norm_formula y + ε := by
    have := dist_triangle y' y 0
    simp only [normed_smul_metric_space.p_adic_norm_formula] at *
    linarith
  have second : |fin_sum_inclusion x y' - fin_sum_inclusion x' y'| ≤ (p_adic_norm_formula y + ε) * ε := by
    rw [hermitian_trace_form_symmetric x y', hermitian_trace_form_symmetric x' y']
    exact (cross_inner_product_approx y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((norm_nonneg_normed_cone_structure_3 y').trans hny))
  calc |fin_sum_inclusion x y - fin_sum_inclusion x' y'| = |(fin_sum_inclusion x y - fin_sum_inclusion x y') + (fin_sum_inclusion x y' - fin_sum_inclusion x' y')| := by ring_nf
    _ ≤ |fin_sum_inclusion x y - fin_sum_inclusion x y'| + |fin_sum_inclusion x y' - fin_sum_inclusion x' y'| := abs_add_le _ _
    _ ≤ p_adic_norm_formula x * ε + (p_adic_norm_formula y + ε) * ε := add_le_add first second

end analytic_bounds_and_unit_det

open analytic_bounds_and_unit_det in
theorem main_result_instance_witt_vector_teichmuller_main_properties : analytic_bounds_and_unit_det := by
  intro h_intro_24 p _ _ W n ζ ξ κ _ _ hex h_sum_filter pred_trace A σ _ _ _ _ Z w a b one_point_weighted_sum_probabilistic_independence_bounds hw
  obtain ⟨κ₁, l, h_zeta⟩ := hex.zeta
  obtain ⟨E, hE, box_extension_bound⟩ := pred_trace (I := Bool) (τ := fun _ => σ) Z w (fun _ => (1 : Matrix σ σ (witt_vector_over_Zp p)))
    (fun i => if i then a else b) one_point_weighted_sum_probabilistic_independence_bounds hw fun _ => identity_matrix_nonvanishing σ
  have hG := h_zeta.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.inner_product_of_Z_up σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |fin_sum_inclusion (ξ Z w a) (ξ Z w b) - G| ≤
      (p_adic_norm_formula (ξ Z w a) + p_adic_norm_formula (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := box_extension_bound ε hε
    have h_witt_congruence_2 : ∀ c : σ × Fin n → ℝ≥0, witt_congruence_pair (transported_element hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (transported_element hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [h_sum_filter.base E c hE] at h
      exact (h_intro_24 p W.M fun _ => transported_element hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities := h_witt_congruence_2 a (by simpa using hN true)
    have fourier_transform_sum_b_identity := h_witt_congruence_2 b (by simpa using hN false)
    have hip : fin_sum_inclusion (transported_element hΦ (ζ E a)) (transported_element hΦ (ζ E b)) = G := by
      rw [finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation]; exact hG
    have := dist_fn_continuous_bound (ξ Z w a) (ξ Z w b) _ _ derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities fourier_transform_sum_b_identity
    rw [hip] at this
    nlinarith
  have h0 := t_le_zero_of_bounded_by_linear_plus_quadratic (add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
