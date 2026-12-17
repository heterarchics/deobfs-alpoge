module
public import Proofs.height_lift_growth_bounds
public import Proofs.finite_place_height_bounds
public import Proofs.bad_place_height_formula

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.chart_data_matrix_quadratic_forms

private theorem log_height_bound_private {G' : ℕ → ℕ} {g : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : structure_equivalence_under_substitution P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y +
      (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, logHeight_zero, zero_div]
  have := (bad_place_height_formula_main_result P F y).2.1
  have := logHeight_nonneg y
  have := discriminant_log_nonneg_valuation_height_bounds_5 F
  positivity

theorem log_height_bound_or_small_value {G G' : ℕ → ℕ}
    (hL : Lift G G') (intro_hypothesis_2 : size_bound_class.entropy_admissibility G) (h_approx_update : Field.field_nonvanishing_polynomial G) (h_param_13 : place_valuation_counting_bound G)
    (h_intro_var_18 : height_bound_framework_2.weighted_family.pair_height_bound_height_bounds_transfer G)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hD : height_bound_implication_chain.pair_orthogonality_condition P T)
    (hB : good_index_and_degree_bound g P T m k f)
    (hF : gaussian_space_structure g P m k f) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : structure_equivalence_under_substitution P.x y) :
    bounded_algebraic_dependence (G' (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.defect_sum y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  classical
  have hG := hL.1
  set d := finrank ℚ F
  obtain ⟨hb1, hb2, h_growth_bound_17, h_vanishing_lift⟩ := lift_growth_bounds_at_g_plus_d hL g d
  by_cases hf : f = 0
  · exact Or.inr (log_height_bound_private hf hq F y hy)
  have theta_in_nonunits := hB.1
  have filter_eval_clear_denominator : m ≤ g := by have := hB.2.1; omega
  obtain ⟨n, R, u, map_step_bound, hnR, kernel_decomp_witness, h_bound_74, hR, hu, left_kernel_of_one_minus_eps, h_extra_22⟩ := h_param_13 g P T m k N f hf hD hB hF
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (grows_at_least_b_plus_two hG g)
  have hg₂ : g ≤ G g + d := hg₁.trans (Nat.le_add_right _ _)
  obtain ⟨pair_bound_result, pair_bound_result_3, pair_bound_result_2⟩ := h_intro_var_18 (G g + d) P T (Fin n) u (pair_bound_monotone hg₂ theta_in_nonunits) hD
    (by rw [Fintype.card_fin]; omega) (fun β i => approx_monotone_in_bound_v2 hg₂ (hu β i)) left_kernel_of_one_minus_eps
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := theta_in_nonunits.2.1 }
  have h_iso : G g + d ≤ G (G g + d) := (Nat.le_add_right _ 2).trans (grows_at_least_b_plus_two hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (theta_in_nonunits.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := theta_in_nonunits.1; have := grows_at_least_b_plus_two hG g; omega
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation (G g + G (G g + d)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => evaluation_divisibility_monotone (by omega) (theta_in_nonunits.2.2.1 l)⟩
  have h_extra_41 : bounded_family_operations (G g + G (G g + d)) E.y (map_step_bound ∪ pair_bound_result) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add kernel_decomp_witness.1 pair_bound_result_3.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact evaluation_divisibility_monotone (by omega) (kernel_decomp_witness.2 a ha)
    · exact evaluation_divisibility_monotone (by omega) (pair_bound_result_3.2 a ha)
  obtain ⟨h, card_bound_11, height_bound_with_discriminant_height_and_lattice_definitions, term_eajelw⟩ := h_approx_update E _ (Fin (P.M + 1)) P.x (map_step_bound ∪ pair_bound_result) bounded_submodule_family P.adjoin_eq_top_4 h_extra_41
  by_cases hyh : aeval y h = 0
  · have h_witt_in_filter : g ≤ G (G g + G (G g + d)) :=
      (hg₁.trans (Nat.le_add_right _ _)).trans ((Nat.le_add_right _ 2).trans (grows_at_least_b_plus_two hG _))
    obtain ⟨H, h_alg_indep_apply, sum_nonneg_2, h_coeff_degree_3⟩ := intro_hypothesis_2.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g + d)))
      (Fin (P.M + 1)) P.x T h rfl (fun l => evaluation_divisibility_monotone h_witt_in_filter (theta_in_nonunits.2.2.1 l)) card_bound_11 height_bound_with_discriminant_height_and_lattice_definitions
    exact Or.inl ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding hb2 sum_nonneg_2, h_coeff_degree_3 F y hy hyh⟩
  obtain ⟨z, h_z_mem, hzx⟩ := term_eajelw F y hy hyh
  have complex_sign_to_zmod2 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases pair_bound_result_2 F z (Nat.le_add_left _ _) (fun a ha => h_z_mem a (Finset.mem_union_right _ ha))
    with hE | formally_smooth_4
  · refine Or.inl (eval_vanishes_monotone hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, j_eq_inv_mul, u_ne_zero_3, h_cond, indicator_threshold_function, hb_result, h_log_le⟩ :=
    h_extra_22 F z (fun a ha => h_z_mem a (Finset.mem_union_left _ ha))
  rw [complex_sign_to_zmod2] at h_log_le h_cond
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := abstract_height_inequality_result F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ indicator_threshold_function hb_result
    hR hfz hy0 j_eq_inv_mul u_ne_zero_3 ((bad_place_height_formula_main_result P F y).2.2 h_cond) h_log_le
  have hmem : ∀ i, f i ∈ z.A := fun i => h_z_mem _ (Finset.mem_union_left _ (h_bound_74 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine log_height_minimality hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hq i, ← hq j]
      ring
    have hi := val_respects_aeval z P.x hxA (p i)
    have hj := val_respects_aeval z P.x hxA (p j)
    rw [complex_sign_to_zmod2] at hi hj
    rw [← hi.2, ← hj.2, ← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hi.1 (hmem j), ← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hj.1 (hmem i), hK]
  have height_sum : ∑ l : Fin m, height_sum_diophantine_approximation_framework_2_2 (fun a => z.val (P.determinant_ratio (u a)))
      (fun a i => z.val (u a i)) (indicator_threshold_function l) (hb_result l) ≤
        m * ((1 / ((G g + d : ℕ) + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| +
          (G (G g + d) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _
      fun l _ => formally_smooth_4 (indicator_threshold_function l) (hb_result l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, complex_sign_to_zmod2] at this
    exact_mod_cast this
  rw [(bad_place_height_formula_main_result P F y).1]
  exact height_bound_inequality_2 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR
    (by positivity) hpf hS height_sum (h_vanishing_lift m filter_eval_clear_denominator) (by exact_mod_cast h_growth_bound_17 m R filter_eval_clear_denominator (by omega))

end bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates
